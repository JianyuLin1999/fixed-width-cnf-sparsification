import WordSaturation

/-!
# Projection of a product space and short transversals
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ}

theorem law_project [DecidableEq V] (f : Finset V → ℝ) (l : ℕ) (t : ℝ) :
    law (univ : Finset (V × Fin l)) t (fun X => f (downstairs X)) =
    law univ ((l:ℝ)*t) f := by
  have hw := collapse (univ : Finset V) l (odds t) f
  rw [univ_product_univ] at hw
  unfold law op
  rw [hw,card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,odds,odds,
    show 1+(Real.exp t - 1) = Real.exp t by ring,Real.exp_nat_mul,mul_comm,pow_mul]

omit [Fintype V] in
theorem lift_part [DecidableEq V] (hl : 0 < l) {B : Finset V}
    {Y : Finset (V × Fin l)} (h : B ⊆ downstairs Y) :
    ∃ F ⊆ Y, F.card = B.card ∧ downstairs F = B := by
  have hex : ∀ v : V, ∃ i : Fin l, v ∈ B → (v,i) ∈ Y := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨⟨w,i⟩,hi,he⟩ := mem_image.mp (h hv)
      exact ⟨i,fun _ => he ▸ hi⟩
    · exact ⟨⟨0,hl⟩,fun h' => (hv h').elim⟩
  choose j hj using hex
  exact ⟨copy B j,image_subset_iff.mpr hj,count_copy j B,downstairs_copy j B⟩

omit [Fintype V] in
theorem project_size [DecidableEq V] (Y : Finset (V × Fin l)) :
    Y.card ≤ (downstairs Y).card*l := by
  have h : Y ⊆ (downstairs Y) ×ˢ (univ : Finset (Fin l)) := by
    intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  simpa using card_le_card h

omit [Fintype V] in
theorem project_add [DecidableEq V] (X Y : Finset (V × Fin l)) :
    downstairs (X ∪ Y) = downstairs X ∪ downstairs Y := image_union _ _

abbrev Sheet (ι J : Type) (l : ℕ) := (ι → J) × Fin l

def spread (ι J : Type) [Fintype ι] [Fintype J] (l : ℕ) : Graph (Sheet ι J l) :=
  (univ.powersetCard (2*Fintype.card J)).filter fun E => holes (downstairs E) = ∅

theorem in_spread {Y : Finset (Sheet ι J l)} :
    Y ∈ spread ι J l ↔ Y.card = 2*Fintype.card J ∧ holes (downstairs Y) = ∅ := by
  simp [spread,mem_powersetCard]

theorem legal_hole {Y : Finset (Sheet ι J l)} {e : ι × J}
    (he : e ∈ holes (downstairs Y)) : Legal (spread ι J l) Y := by
  intro E hE h
  obtain ⟨x,hx,hy⟩ := hit_all.mp (in_spread.mp hE).2 e
  exact disjoint_left.mp ((mem_holes _ _).mp he) (mem_cell.mpr hy) (image_subset_image h hx)

theorem find_edge [AddGroup J] [Nonempty ι] (hl : 0 < l)
    {Y : Finset (Sheet ι J l)} (hn : 2*Fintype.card J ≤ Y.card)
    (ha : holes (downstairs Y) = ∅)
    (hd : Fintype.card J * (univ \ downstairs Y).card ≤ Fintype.card (ι → J)) :
    ¬Legal (spread ι J l) Y := by
  obtain ⟨B,hB,hb,hh⟩ := saturation ha hd
  obtain ⟨F,hF,hc,hj⟩ := lift_part hl hB
  have hk : 0 < Fintype.card J := Fintype.card_pos
  obtain ⟨E,hu,hy,he⟩ := exists_subsuperset_card_eq hF (by omega) hn
  have hz : holes (downstairs E) = ∅ := by
    apply hit_all.mpr
    intro e
    obtain ⟨x,hx,hx'⟩ := hit_all.mp hh e
    exact ⟨x,image_subset_image hu (hj.symm ▸ hx : x ∈ downstairs F),hx'⟩
  exact fun h => h E (in_spread.mpr ⟨he,hz⟩) hy

end
end Flagship.Containers.Routing.Sprinkle.Words

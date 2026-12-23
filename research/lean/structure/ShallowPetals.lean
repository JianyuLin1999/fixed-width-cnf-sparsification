import ShallowExplicit

/-!
# Forcing full payment for one star
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem petal_lower (hq : 0 < q) (hu : q ≤ 1) (hm : 1 ≤ m*q)
    {e : Fin m → V} (hi : Injective e) (hd : ∀ i, e i ∉ F)
    (he : ∀ i, insert (e i) F ∈ H) (hc : Covers G (through H F)) :
    q^F.card ≤ bill q G := by
  rw [bill_sum]
  by_cases h : ∃ T ∈ G, T ⊆ F
  · obtain ⟨T,ht,hs⟩ := h
    exact (pow_le_pow_of_le_one hq.le hu (card_le_card hs)).trans
      (single_le_sum (f:=fun S => q^S.card) (fun _ _ => by positivity) ht)
  have h₀ (i : Fin m) : insert (e i) F ∈ through H F :=
    mem_filter.mpr ⟨he i,subset_insert _ _⟩
  choose g hg hs using fun i => hc.1 _ (h₀ i)
  have hv (i) : e i ∈ g i := by
    by_contra ha
    refine h ⟨g i,hg i,fun v hv => ?_⟩
    exact (mem_insert.mp (hs i hv)).resolve_left (fun hx => ha (hx ▸ hv))
  have hj : Injective g := by
    intro i j hij
    apply hi
    have h : e i ∈ g j := hij ▸ hv i
    exact (mem_insert.mp (hs j h)).resolve_right (hd i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show univ.image g ⊆ G from by
      intro T ht; obtain ⟨i,_,rfl⟩ := mem_image.mp ht; exact hg i)
    (fun _ _ _ => by positivity))
  rw [sum_image hj.injOn]
  have ha (i : Fin m) (_ : i ∈ univ) : q^(F.card+1) ≤ q^(g i).card := by
    have h₁ := card_le_card (hs i)
    rw [card_insert_of_notMem (hd i)] at h₁
    exact pow_le_pow_of_le_one hq.le hu h₁
  refine le_trans ?_ (sum_le_sum ha)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hm (pow_nonneg hq.le F.card)]

theorem petals (hb : Based H W) (hq : 0 < q) (hu : q ≤ 1) (hm : 1 ≤ m*q)
    {e : Fin m → V} (hi : Injective e) (hd : ∀ i, e i ∉ F)
    (he : ∀ i, insert (e i) F ∈ H) (hf : F.Nonempty) :
    fee q H F = q^F.card := by
  obtain ⟨G,hc,h,_⟩ := Half.optimal (based hb F) q
  exact le_antisymm (buy hb hq.le hf) ((petal_lower hq hu hm hi hd he hc).trans_eq h)

end
end Flagship.Containers.Routing.Traces

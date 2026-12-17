import WordPrice

/-!
# The exact integral price of the input
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def basis (ι J : Type) [Fintype ι] [Fintype J] : Graph (ι → J) :=
  (univ.powersetCard (2*Fintype.card J)).filter fun E => holes E = ∅

theorem in_basis {Y : Finset (ι → J)} :
    Y ∈ basis ι J ↔ Y.card = 2*Fintype.card J ∧ holes Y = ∅ := by
  simp [basis,mem_powersetCard]

theorem included (l : ℕ) : blow (basis ι J) l ⊆ spread ι J l := by
  intro Y hy
  obtain ⟨E,he,b,rfl⟩ := in_blow.mp hy
  rw [in_spread,count_copy,downstairs_copy]
  exact in_basis.mp he

variable [AddGroup J] {l : ℕ}

omit [AddGroup J] in
theorem room (hn : 4*Fintype.card J ≤ Fintype.card (ι → J)) (hl : 0 < l) :
    2*Fintype.card J ≤ Fintype.card (Sheet ι J l) := by
  unfold Sheet
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (show 2*Fintype.card J ≤ Fintype.card (ι → J) by omega).trans
    (Nat.le_mul_of_pos_right _ hl)

theorem all_short (hn : 4*Fintype.card J ≤ Fintype.card (ι → J)) (hl : 0 < l)
    {A : Finset (Sheet ι J l)} (ha : A.card ≤ Fintype.card J) :
    Legal (spread ι J l) A ∧ ∃ E ∈ spread ι J l, A ⊆ E := by
  let B := copy (univ.image (batchAt (0 : ι → J))) (fun _ => (⟨0,hl⟩ : Fin l))
  have hb : B.card ≤ Fintype.card J := by unfold B; rw [count_copy]; exact card_image_le.trans_eq card_univ
  have hk : 0 < Fintype.card J := Fintype.card_pos
  constructor
  · intro E he hs
    have := (in_spread.mp he).1
    have := card_le_card hs
    omega
  have hu := card_union_le A B
  obtain ⟨E,he,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (A ∪ B)) (by omega)
    ((room hn hl).trans_eq card_univ.symm)
  have hh : holes (downstairs E) = ∅ := by
    apply hit_all.mpr
    intro e
    have hz : holes (downstairs B) = ∅ := by unfold B; rw [downstairs_copy,exact_block]
    obtain ⟨x,hx,hy⟩ := hit_all.mp hz e
    exact ⟨x,image_subset_image (subset_union_right.trans he) hx,hy⟩
  exact ⟨E,in_spread.mpr ⟨hc,hh⟩,subset_union_left.trans he⟩

theorem input_upper (e : ι × J) (hn : 4*Fintype.card J ≤ Fintype.card (ι → J)) (hl : 0 < l)
    (q : ℝ) : ∃ G, Covers G (spread ι J l) ∧
      bill q G = q * (Fintype.card (Sheet ι J l) / (Fintype.card J:ℝ)) := by
  let D := cell e ×ˢ (univ : Finset (Fin l))
  refine ⟨D.image singleton,⟨?_,?_⟩,?_⟩
  · intro E he
    obtain ⟨x,hx,hy⟩ := hit_all.mp (in_spread.mp he).2 e
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hd : z ∈ D := mem_product.mpr ⟨mem_cell.mpr hy,mem_univ _⟩
    exact ⟨{z},mem_image_of_mem _ hd,singleton_subset_iff.mpr hz⟩
  · intro F hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact ⟨singleton_nonempty x,(all_short hn hl (by rw [card_singleton]; exact Fintype.card_pos)).2⟩
  · rw [bill,price,sum_image (Finset.singleton_injective.injOn)]
    simp only [prod_singleton,sum_const,nsmul_eq_mul,D,card_product,card_univ,Fintype.card_fin,
      Nat.cast_mul,real_cell,size,Sheet,Fintype.card_prod]
    ring

variable [Nontrivial J] [Nonempty ι]

theorem basis_bound (hn : 4*Fintype.card J ≤ Fintype.card (ι → J)) {A : Finset (ι → J)}
    (ha : Legal (basis ι J) A) : size ι J ≤ ((univ \ A).card:ℝ) := by
  rcases eq_empty_or_nonempty (holes A) with h | ⟨e,he⟩
  · have hk : 0 < Fintype.card J := Fintype.card_pos
    obtain ⟨e⟩ := (inferInstance : Nonempty (ι × J))
    rw [← real_cell e,Nat.cast_le]
    by_contra! hh
    have h₁ : 2*(cell e).card ≤ Fintype.card (ι → J) :=
      (Nat.mul_le_mul_right _ (show 2 ≤ Fintype.card J from Fintype.one_lt_card)).trans_eq
        (cell_size e)
    have h₂ := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ] at h₂
    obtain ⟨B,hB,hb,hj⟩ := saturation h ((Nat.mul_le_mul_left _ hh.le).trans_eq (cell_size e))
    obtain ⟨E,hE,hE',he⟩ := exists_subsuperset_card_eq (n:=2*Fintype.card J) hB (by omega) (by omega)
    have ht : holes E = ∅ := by
      apply hit_all.mpr
      intro f
      obtain ⟨x,hx,hy⟩ := hit_all.mp hj f
      exact ⟨x,hE hx,hy⟩
    exact ha E (in_basis.mpr ⟨he,ht⟩) hE'
  · rw [← real_cell e,Nat.cast_le]
    exact card_le_card (subset_sdiff.mpr ⟨subset_univ _,(mem_holes _ _).mp he⟩)

theorem input_lower (hn : 4*Fintype.card J ≤ Fintype.card (ι → J)) (hl : 0 < l)
    (hq : 0 ≤ q) (hq' : 1 ≤ q*l) :
    Heavy q (q * (Fintype.card (Sheet ι J l) / (Fintype.card J:ℝ))) (spread ι J l) := by
  have hh := large_section hl hq' (H:=basis ι J) (a:=size ι J) (fun _ => basis_bound hn)
  convert subprice hq (included l) hh using 1
  unfold Sheet
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,size]
  ring

end
end Flagship.Containers.Routing.Sprinkle.Words

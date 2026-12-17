import LeafBlocks

/-!
# Exact cost under cloning and replication
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

omit [DecidableEq V] in
theorem pay (hh : Heavy q x H) (hq : 0 ≤ q) (hc : ∀ E ∈ H, ∃ F ∈ A, F ⊆ E)
    (ha : ∀ F ∈ A, F.Nonempty) : x ≤ bill q A := by
  classical
  let G := A.filter fun F => ∃ E ∈ H, F ⊆ E
  have h : Covers G H := by
    constructor
    · intro E he
      obtain ⟨F,hF,hFE⟩ := hc E he
      exact ⟨F,mem_filter.mpr ⟨hF,E,he,hFE⟩,hFE⟩
    · intro F hf
      obtain ⟨hu,he⟩ := mem_filter.mp hf
      exact ⟨ha _ hu,he⟩
  refine (hh _ h).trans ?_
  rw [bill_sum,bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem pay_points (hh : Heavy q x H) (hq : 0 ≤ q) (Z : Finset V)
    (hc : ∀ E ∈ H, ∃ v ∈ Z, v ∈ E) : x ≤ Z.card*q := by
  let S := Z.image fun v => ({v} : Finset V)
  have hp : x ≤ bill q S := by
    refine pay hh hq ?_ ?_
    · intro E he
      obtain ⟨v,hv,he'⟩ := hc E he
      exact ⟨{v},mem_image_of_mem _ hv,singleton_subset_iff.mpr he'⟩
    · intro F hF
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hF
      exact singleton_nonempty _
  refine hp.trans ?_
  unfold S
  rw [bill_sum,sum_image (by intro a _ b _ hab; simpa using hab)]
  simp

theorem stock_heavy (hs : 0 < s) (n : ℕ) :
    Heavy 1 (↑(n*(s+1) : ℕ)) (stock s n) := by
  have hr : ranked (block s) univ (s+1) := by
    intro E he
    obtain ⟨S,hc,rfl⟩ := in_block.mp he
    exact ⟨insert_nonempty _ _,subset_univ _,by rw [row_size,hc]⟩
  simpa [stock,Nat.cast_mul] using
    many_heavy hr (univ : Finset (Fin n)) zero_le_one (block_heavy hs)

theorem cost_lower (hs : 0 < s) (n : ℕ) (hm : 0 < m) :
    Heavy (1/m) (↑(n*(s+1) : ℕ)) (garden s n m) := by
  intro G hg
  obtain ⟨J,hj,h⟩ := project_price hm (by norm_num : (0:ℝ) ≤ 1) hg
  exact (stock_heavy hs n _ hj).trans h

theorem stock_hits (hs : 0 < s) (n : ℕ) :
    ∃ P : Finset (Board s n), P.card = n*(s+1) ∧
      ∀ E ∈ stock s n, ∃ v ∈ P, v ∈ E := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr
    (show s+1 ≤ (univ : Finset (Slot s)).card by simp [Slot]; omega)
  have hc := (mem_powersetCard.mp hA).2
  refine ⟨(A.image Sum.inl) ×ˢ univ,?_,?_⟩
  · rw [card_product,card_image_of_injective _ Sum.inl_injective,hc,card_univ,
      Fintype.card_fin,mul_comm]
  intro E he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp hi
  obtain ⟨S,hS,rfl⟩ := in_block.mp hf
  have h : ∃ v ∈ A, v ∈ S := by
    by_contra! hh
    have h₀ : A ⊆ univ \ S := fun v hv => mem_sdiff.mpr ⟨mem_univ v,hh _ hv⟩
    have ha := card_le_card h₀
    rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin] at ha
    omega
  obtain ⟨v,hv,h'⟩ := h
  exact ⟨(Sum.inl v,i),mem_product.mpr ⟨mem_image_of_mem _ hv,mem_univ _⟩,
    in_copy.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ h'),rfl⟩⟩

theorem cost_exact (hs : 0 < s) (n : ℕ) (hm : 0 < m) :
    Heavy (1/m) (↑(n*(s+1) : ℕ)) (garden s n m) ∧
    ∃ G, Covers G (garden s n m) ∧ bill (1/m) G = (↑(n*(s+1) : ℕ)) := by
  have hp := cost_lower hs n hm
  obtain ⟨G,hG,hh⟩ := optimum (level s n m).base (1/m)
  refine ⟨hp,G,hG,le_antisymm ?_ (hp G hG)⟩
  obtain ⟨P,hP,hf⟩ := stock_hits hs n
  have h := pay_points hh (by positivity) (P ×ˢ (univ : Finset (Fin m))) (by
    intro D hd
    obtain ⟨E,he,a,rfl⟩ := in_blow.mp hd
    obtain ⟨v,hv,hv'⟩ := hf _ he
    exact ⟨(v,a v),mem_product.mpr ⟨hv,mem_univ _⟩,in_copy.mpr ⟨hv',rfl⟩⟩)
  rw [card_product,hP,card_univ,Fintype.card_fin,Nat.cast_mul] at h
  refine h.trans (le_of_eq ?_)
  field_simp

end
end Flagship.Containers.Routing.Leaves

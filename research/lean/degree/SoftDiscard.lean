import SoftCopy

/-!
# How many blocks can tests of size at least two remove?
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}

open Cross.Dense

def avoid (H X : Graph V) := H.filter (fun E => ∀ T ∈ X, ¬ T ⊆ E)

theorem mem_avoid (he : E ∈ avoid H C) : E ∈ H ∧ ∀ T ∈ C, ¬ T ⊆ E :=
  mem_filter.mp he

theorem discarded (hh : regular H k W) (hq : 0 < q) (hu : q ≤ 1)
    (hx : ∀ P ∈ C, 2 ≤ P.card) :
    (H \ avoid H C).card*q^k ≤ bill q C := by
  have h (E) (he : E ∈ H \ avoid H C) : ∃ T ∈ C, T ⊆ E := by
    obtain ⟨he,h⟩ := mem_sdiff.mp he
    by_contra! hn
    exact h (mem_filter.mpr ⟨he,hn⟩)
  choose! f hf hs using h
  have hi : Set.InjOn f ↑(H \ avoid H C) := by
    intro E he F hF heq
    by_contra hn
    have hsub : f E ⊆ E ∩ F := subset_inter (hs E he) (heq.symm ▸ hs F hF)
    have hu := (card_le_card hsub).trans
      (hh.1 E (mem_sdiff.mp he).1 F (mem_sdiff.mp hF).1 hn)
    have := hx _ (hf E he)
    omega
  have ht : (H \ avoid H C).image f ⊆ C := by
    intro P hp
    obtain ⟨E,he,rfl⟩ := mem_image.mp hp
    exact hf E he
  rw [bill_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity))
  rw [sum_image hi,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun E he => pow_le_pow_of_le_one hq.le hu
    ((card_le_card (hs E he)).trans_eq (hh.2 _ (mem_sdiff.mp he).1).2)

theorem after_discard (hh : rich H k ((m+1)*l) W) (hq : 0 < q) (hu : q ≤ 1)
    (he : q ≤ l*q^k) (hx : ∀ P ∈ C, 2 ≤ P.card) (hc : bill q C ≤ m*q*W.card) :
    rich (avoid H C) k l W := by
  have h : avoid H C ⊆ H := filter_subset ..
  refine ⟨⟨fun _ he _ hf => hh.1.1 _ (h he) _ (h hf),fun _ he => hh.1.2 _ (h he)⟩,?_⟩
  have hc' : (H \ avoid H C).card ≤ m*l*W.card := by
    have ht := (discarded hh.1 hq hu hx).trans (hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
    have hs : ((H \ avoid H C).card:ℝ) ≤ ((m*l*W.card:ℕ):ℝ) := by
      refine le_of_mul_le_mul_right (ht.trans_eq ?_) (pow_pos hq k)
      push_cast
      ring
    exact_mod_cast hs
  intro S hs ht
  have hi : induced H S ⊆ induced (avoid H C) S ∪ (H \ avoid H C) := by
    intro E hE
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hE
    by_cases he : E ∈ avoid H C
    · exact mem_union_left _ (mem_filter.mpr ⟨he,h₂⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h₁,he⟩)
  have hu := (hh.2 S hs ht).trans ((card_le_card hi).trans (card_union_le ..))
  rw [Nat.add_mul,one_mul,Nat.add_mul] at hu
  omega

end
end Flagship.Containers.Routing.Soft.Families

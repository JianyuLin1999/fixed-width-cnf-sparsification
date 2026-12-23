import DegreeSections
import DecisionTogether

/-!
# Separating edges by the number of points outside a forced set
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

def smallAt (H : Graph V) (S : Finset V) (m : ℕ) :=
  H.filter fun E => (E \ S).card ≤ m

def largeAt (H : Graph V) (S : Finset V) (m : ℕ) :=
  H.filter fun E => ¬(E \ S).card ≤ m

theorem parts (H : Graph V) (S B : Finset V) (m : ℕ) :
    residual H S B =
      residual (smallAt H S m) S B ∪ residual (largeAt H S m) S B := by
  conv_lhs => rw [←filter_union_filter_not_eq (fun E => (E \ S).card ≤ m) H]
  simp only [residual,induced,filter_union,image_union,smallAt,largeAt]

theorem small_size (H : Graph V) (S B : Finset V) (m : ℕ) :
    ∀ E ∈ residual (smallAt H S m) S B, E.card ≤ m := by
  intro E he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  exact (mem_filter.mp (mem_filter.mp hf).1).2

theorem large_size (H : Graph V) (S B : Finset V) (m : ℕ) :
    ∀ E ∈ residual (largeAt H S m) S B, m < E.card := by
  intro E he
  obtain ⟨F,hf,rfl⟩ := mem_image.mp he
  exact lt_of_not_ge (mem_filter.mp (mem_filter.mp hf).1).2

theorem long_only (H : Graph V) (S : Finset V) (m : ℕ) :
    largeAt H S m ⊆ largeAt H ∅ m := by
  intro E he
  obtain ⟨h,hs⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h,fun ht => hs ((card_le_card
    (sdiff_subset_sdiff Subset.rfl (empty_subset S))).trans ht)⟩

omit [DecidableEq V] in
theorem large_cost (hq : 0 ≤ q) (hu : q ≤ 1) (he : ∀ E ∈ G, m < E.card) :
    bill q G ≤ q^m*q*G.card := by
  rw [bill_sum]
  calc
    _ ≤ ∑ _E ∈ G, q^(m+1) := sum_le_sum fun E h => pow_le_pow_of_le_one hq hu (he E h)
    _ = _ := by rw [sum_const,nsmul_eq_mul,pow_succ,mul_comm]

end
end Flagship.Containers.Routing.Degree

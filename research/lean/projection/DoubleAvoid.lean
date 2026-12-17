import LocalSides

/-!
# First and second moments of a single fiber

The probability that two candidate completions survive is exactly the
probability of avoiding the union of their forbidden labels.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section

variable {E Y : Type} [DecidableEq E]

def survivors (T : Finset Y) (f : Y → Finset E) (H : Finset E) :=
  T.filter fun y => Disjoint H (f y)

def number (T : Finset Y) (f : Y → Finset E) (H : Finset E) :=
  ((survivors T f H).card:ℝ)

theorem number_nn (T : Finset Y) (f : Y → Finset E) (H : Finset E) :
    0 ≤ number T f H := Nat.cast_nonneg _

theorem number_mono {T T' : Finset Y} (ht : T ⊆ T') (f : Y → Finset E) (H : Finset E) :
    number T f H ≤ number T' f H :=
  Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ht))

theorem pair_survives (T : Finset Y) (f : Y → Finset E) (H : Finset E) :
    number T f H ^ 2 =
      number (T ×ˢ T) (fun p => f p.1 ∪ f p.2) H := by
  have ht : survivors (T ×ˢ T) (fun p => f p.1 ∪ f p.2) H =
      survivors T f H ×ˢ survivors T f H := by
    ext p
    simp only [survivors,mem_filter,mem_product,disjoint_union_right]
    tauto
  rw [number,number,ht,card_product,Nat.cast_mul,sq]

variable [Fintype E]

theorem first_sum (T : Finset Y) (f : Y → Finset E) (q : ℝ) :
    ∑ H : Finset E, source q H * number T f H =
      ∑ y ∈ T, Real.exp (-q*(f y).card) := by
  simp only [number,survivors,card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simpa only [mass,sum_filter] using avoidance (f y) q

theorem second_sum (T : Finset Y) (f : Y → Finset E) (q : ℝ) :
    ∑ H : Finset E, source q H * number T f H ^ 2 =
      ∑ y ∈ T, ∑ z ∈ T, Real.exp (-q*(f y ∪ f z).card) := by
  simp_rw [pair_survives]
  rw [first_sum,sum_product]

end
end Robust

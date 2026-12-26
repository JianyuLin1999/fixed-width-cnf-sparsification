import SplitCapGraph
import SpectrumProduct

/-!
# The first increase after an integer
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

/-- Distance from m to the least price with more than 2^m simultaneous optima. -/
def firstExcess (m : ℕ) : ℝ := threshold 2 (2^m+1) - m

theorem jump_price (m : ℕ) :
    2^m < index 2 (m+firstExcess m) ∧ 4/9 < firstExcess m ∧ firstExcess m ≤ 1 := by
  let x := threshold 2 (2^m+1)
  have hh := threshold_min (le_refl 2) (2^m+1)
  have h₀ : 0 ≤ (m:ℝ)+4/9 := by positivity
  have he := graph_four_ninths (m:=m) (T:=(m:ℝ)+4/9) (by linarith) le_rfl
  have ht : (m:ℝ)+4/9 < x := by
    by_contra! hu
    have hl := (threshold_iff (le_refl 2) h₀ _).mp hu
    rw [he] at hl
    omega
  have hu : x ≤ (m:ℝ)+1 := by
    apply (threshold_iff (le_refl 2) (by positivity : 0 ≤ (m:ℝ)+1) _).mpr
    rw [←Nat.cast_add_one,graph_integer,pow_succ]
    have hp : 0 < (2:ℕ)^m := by positivity
    omega
  change 2^m < index 2 (m+(x-m)) ∧ 4/9 < x-m ∧ x-m ≤ 1
  rw [add_sub_cancel]
  exact ⟨hh.2,by linarith,by linarith⟩

theorem jump_at (hm : (m:ℝ) ≤ T) :
    firstExcess m ≤ T-m ↔ 2^m < index 2 T := by
  rw [firstExcess,sub_le_sub_iff_right,threshold_iff (le_refl 2) ((Nat.cast_nonneg m).trans hm)]
  exact Iff.rfl

theorem jump_decreases (h : m ≤ n) : firstExcess n ≤ firstExcess m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨ht,hx,_⟩ := jump_price m
  have hp : (0:ℝ) ≤ m + firstExcess m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hu := Spectrum.product (by decide : 1 ≤ 2) hp (Nat.cast_nonneg k)
  rw [graph_integer] at hu
  have hn : ((m+k:ℕ):ℝ) ≤ m + firstExcess m + k := by push_cast; linarith
  have hi := (jump_at hn).mpr (by
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht (by positivity)) hu)
  push_cast at hi ⊢
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

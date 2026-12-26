import SplitCapDouble
import SplitCapStable

/-!
# The full normalized graph profile is constant from level 137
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

theorem graph_tail (hm : 137 ≤ m) (h₀ : 0 ≤ s) (hs : s < 1) :
    index 2 (m+s) = 2^(m-137) * index 2 (137+s) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Nat.cast_succ,graph_double hm h₀ hs,ih,
      show m+1-137 = (m-137)+1 by omega,pow_succ]
    ring

theorem graph_profile (hm : 137 ≤ m) (h₀ : 0 ≤ s) (hs : s < 1) :
    (index 2 (m+s):ℝ)/(2:ℝ)^m = (index 2 (137+s):ℝ)/(2:ℝ)^137 := by
  rw [graph_tail hm h₀ hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm,←pow_add,Nat.sub_add_cancel hm,mul_comm]

theorem all_levels (h₀ : 0 ≤ s) :
    (∀ m : ℕ, index 2 (m+s) = 2^m) ↔ index 2 (137+s) = 2^137 := by
  have hr (m : ℕ) : index 2 (m+s) = 2^m ↔ s < firstExcess m := by
    simpa only [add_sub_cancel_left] using
      (jump_interval (m:=m) (T:=(m:ℝ)+s) (by linarith))
  have hu : index 2 (137+s) = 2^137 ↔ s < firstExcess 137 := by
    simpa using hr 137
  refine ⟨fun h => hu.mpr ((hr 137).mp (h 137)),fun h m => (hr m).mpr ?_⟩
  exact lt_of_lt_of_le (hu.mp h) (jump_minimum m)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

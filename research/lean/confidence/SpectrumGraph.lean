import SpectrumFive
import SpectrumProduct
import EdgeWeighted

/-!
# Exact leading constants for graphs up to price three and at all integers
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Filter Topology

theorem graph_bound (hT : 0 ≤ T) : (index 2 T : ℝ) ≤ (2:ℝ)^T := by
  rcases hT.eq_or_lt with h|h
  · subst T; simp [zero_index]
  apply le_of_tendsto (limit (r:=2) (by decide) h.le false)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hu : worst 2 T t false ≤ exp (-((t-log (2-exp (-t)))*T)) :=
    dominate (by decide) h ht false fun _ _ _ hq hr hc =>
      Dyad.Exact.weighted hr (fun _ => hq) ht.le hc
  refine (mul_le_mul_of_nonneg_left hu (exp_pos (t*T)).le).trans ?_
  rw [←exp_add,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh : 0 < 2-exp (-t) := by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)]
  have hl := Real.log_le_log hh (sub_le_self (2:ℝ) (exp_pos _).le)
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hl h.le])

theorem graph_integer (m : ℕ) : index 2 m = 2^m := by
  have h := graph_bound (Nat.cast_nonneg m)
  rw [Real.rpow_natCast] at h
  apply le_antisymm _ (powers (by decide) le_rfl)
  exact_mod_cast h

theorem graph_two (hT : 1 ≤ T) (ht : T < 2) : index 2 T = 2 :=
  le_antisymm (at_most_two (zero_le_one.trans hT) ht)
    ((unit (by decide : 1 ≤ 2)).trans (index_mono (by decide) zero_le_one hT))

theorem graph_four (hT : 2 ≤ T) (ht : T < 3) : index 2 T = 4 := by
  refine le_antisymm (at_most_four (by linarith) ht) ?_
  exact powers (r:=2) (m:=2) (by decide) (by simpa using hT)

theorem graph_steps (hT : 0 ≤ T) (ht : T ≤ 3) :
    index 2 T = if T < 1 then 1 else if T < 2 then 2 else if T < 3 then 4 else 8 := by
  split
  · exact below_one (by decide) hT (by assumption)
  split
  · exact graph_two (by linarith) (by assumption)
  split
  · exact graph_four (by linarith) (by assumption)
  have he : T = 3 := by linarith
  subst T
  simpa using graph_integer 3

end
end Flagship.Containers.Routing.Precision.Spectrum

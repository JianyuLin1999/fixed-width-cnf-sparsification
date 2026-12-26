import DelayBound
import SpectrumLimit

/-!
# A rank-only coefficient bound at every price
-/
namespace Flagship.Containers.Routing.Delay
open Finset Function Fragments Real
open Profile Pivotal Precision Precision.Spectrum
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {w : V → ℝ} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z M T L u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

open Filter Topology

theorem all_times (hw : ∀ v, 0 ≤ w v) (hr : ranked H W r) (h₁ : 1 ≤ r)
    (hT : 0 ≤ T) (hc : Costly H w T) (ht : 0 ≤ t) :
    survive H W w t ≤ exp (-((t-min t (allowance r))*T)) := by
  rcases le_total (allowance r) t with h|h
  · rw [min_eq_right h]
    exact weighted hw hr h₁ hT hc ht
  rw [min_eq_left h,sub_self,zero_mul,neg_zero,exp_zero,survive,←Profile.fixed W w t 1]
  exact Profile.monotone ht (fun v _ => hw v) (fun _ _ => by unfold okay; split <;> norm_num)

theorem spectrum (hr : 1 ≤ r) (hT : 0 ≤ T) (ht : 0 < t) (strict : Bool) :
    worst r T t strict ≤ exp (-((t-min t (allowance r))*T)) := by
  rcases hT.eq_or_lt with h|h
  · rw [←h,zero_worst hr ht,mul_zero,neg_zero,exp_zero]
  exact dominate hr h ht strict
    (fun _ _ _ hq h' hc => all_times (fun _ => hq.le) h' hr hT hc ht.le)

theorem scaled (hr : 1 ≤ r) (hT : 0 ≤ T) (ht : 0 < t) (strict : Bool) :
    exp (t*T)*worst r T t strict ≤ exp (min t (allowance r)*T) := by
  refine (mul_le_mul_of_nonneg_left (spectrum hr hT ht strict) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  exact le_of_eq (by ring)

theorem bound_index (hr : 1 ≤ r) (hT : 0 ≤ T) :
    (Spectrum.index r T : ℝ) ≤ exp (allowance r*T) := by
  refine le_of_tendsto (Spectrum.limit hr hT false) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (scaled hr hT ht false).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hT))

theorem rank_power (hr : 2 ≤ r) (hT : 0 ≤ T) :
    (Spectrum.index r T : ℝ) ≤ (r:ℝ) ^ (2^(66:ℕ)*T) := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [rpow_def_of_pos hp]
  refine (bound_index (by omega) hT).trans (exp_le_exp.mpr ?_)
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right (Erasure.scale_le_log hr) hT]

theorem ordinary (hr : ranked H W r) (h₁ : 1 ≤ r) (hq : 0 < q)
    (hp : 0 ≤ p) (hp' : p < 1) (hT : 0 ≤ T) (hh : Heavy q T H) :
    coin W p (okay H) ≤ exp (-((-log (1-p)/q-allowance r)*T)) := by
  have ht : 0 ≤ -log (1-p)/q := div_nonneg
    (neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))) hq.le
  have hb := weighted (w:=fun _ => q) (fun _ => hq.le) hr h₁ hT
    (Precision.lower (fun _ => hq) hh) ht
  rw [Profile.survive,Profile.constant_weight,div_mul_cancel₀ _ hq.ne'] at hb
  rwa [Precision.Dyad.bernoulli_law hp']

end
end Flagship.Containers.Routing.Delay

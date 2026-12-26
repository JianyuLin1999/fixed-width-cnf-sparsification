import RepairClock
import RepairCoarse

/-!
# Separating the Bernoulli time change from structural error
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def coinSlack (H : Graph V) (W : Finset V) (t q T : ℝ) :=
  -log (coin W (t*q) (okay H)) - (t-rebate t)*T

theorem ordinary_lower (hr : ranked H W 2) (ht : 0 < t) (hq : 0 < q) (hu : t*q < 1)
    (hc : Costly H (fun _ => q) T) (hT : 0 ≤ T) :
    max (strength t*rho H (fun _ => q) W) ((1-exp (-t))*(actual t q-t)*T) ≤
      coinSlack H W t q T := by
  have h₁ := actual_ge ht hq hu
  have h₂ := ht.trans_le h₁
  have hp := (Profile.safe (w:=fun _ => q) hr.base h₂.le (fun _ _ => hq)).1
  have h₃ := Precision.ordinary hq (mul_pos ht hq).le hu.le H W
  rw [actual_law hq hu,mul_div_cancel_right₀ _ hq.ne'] at h₃
  rw [coinSlack,actual_law hq hu]
  change _ ≤ Dloss _ _ _ _ - _
  apply max_le
  · have hh : Dloss H W (fun _ => q) t ≤ Dloss H W (fun _ => q) (actual t q) :=
      neg_le_neg (log_le_log hp h₃)
    linarith only [hh,lower hr (fun _ => hq) ht hc]
  linarith only [loss hr (fun _ => hq) h₂.le hc,mul_le_mul_of_nonneg_right (curve_gain ht h₁) hT]

theorem clock_upper (hr : ranked H W 2) (ht : 0 < t) (hq : 0 < q) (hu : t*q < 1)
    (hg : Covers G H) (hτ : τ = Fragments.price (fun _ => q) G) :
    coinSlack H W t q τ ≤ upperRate (2*t)*rho H (fun _ => q) W +
      (2+4*t)*(actual t q-t)*τ := by
  have h₁ := actual_ge ht hq hu
  have h₂ := ht.trans_le h₁
  have h₃ : 0 ≤ τ := hτ.symm ▸ nn (fun _ => hq) G
  rw [coinSlack,actual_law hq hu]
  change Dloss H W (fun _ => q) (actual t q) - _ ≤ _
  have hn := rho_nn (fun _ => hq) H W
  rcases le_total (actual t q) (2*t) with ha|ha
  · have hh := upper hr (fun _ => hq) h₂ (to_hits hg)
    rw [←hτ] at hh
    have hc : rebate t ≤ rebate (actual t q) := by
      apply log_le_log (by linarith [safe_time ht.le] : 0 < 2-exp (-t))
      linarith only [exp_le_exp.mpr (neg_le_neg h₁)]
    have hr' : upperRate (actual t q) ≤ upperRate (2*t) := by unfold upperRate; nlinarith
    have hh' : actual t q - t ≤ (2+4*t)*(actual t q - t) :=
      le_mul_of_one_le_left (sub_nonneg.mpr h₁) (by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_right hc h₃,mul_le_mul_of_nonneg_right hr' hn,
      mul_le_mul_of_nonneg_right hh' h₃]
  have hb : 1/2 ≤ t*q := by
    by_contra! hh
    have hx := actual_upper hq hh.le
    linarith only [ha,hx,mul_lt_mul_of_pos_left hh ht]
  have hh := coarse_cover hr hq h₂.le hb hg
  rw [←hτ] at hh
  have hi : actual t q*(1+2*t) ≤ (2+4*t)*(actual t q-t) := by
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+2*t by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right hi h₃,mul_nonneg (curve_pos ht).le h₃,
    mul_nonneg (upperRate_pos (show 0 < 2*t by positivity)).le hn]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

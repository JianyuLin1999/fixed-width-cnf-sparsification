import RepairSlope
import BendUniform

/-!
# Stability of the sharp avoidance bound in logarithmic scale
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem interval_bonus {H : Graph V} {W : Finset V} {t T : ℝ}
    (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hc : Costly H w T)
    (ht : Regime K t) (ha : 1/K ≤ a) (ha' : a ≤ t) :
    bonus H W w t (editSlope K*(t-a)) T ≤ Dloss H W w t := by
  let F := fun u => Dloss H W w u - bonus H W w u (editSlope K*(u-a)) T
  let g := fun u => speed H W w u - (2/(2+rate u 1)*T + editSlope K*rho H w W)
  have h₀ : 0 < a := (one_div_pos.mpr ht.pos).trans_le ha
  have hi : 0 ≤ F a := by
    simpa only [F,bonus,sub_self,mul_zero,zero_mul,add_zero,sub_nonneg] using
      loss hr hw h₀.le hc
  have hd : ∀ u ∈ Set.Icc a t, HasDerivAt F (g u) u := by
    intro u hu
    have hv := h₀.trans_le hu.1
    have hy := (((hasDerivAt_id' u).sub_const a).const_mul (editSlope K)).mul_const (rho H w W)
    rw [mul_one] at hy
    exact (Profile.derivative hr.base hv (fun v _ => hw v)).sub
      (((curve_d hv).mul_const T).add hy)
  by_contra! hx
  obtain ⟨u,hu,h₁,h₂⟩ := descending ha' hi (sub_neg.mpr hx) hd
  have hb : Regime K u := ⟨ht.large,ha.trans hu.1,hu.2.trans ht.high⟩
  have he : Control H W w u (editSlope K*(u-a)) := by
    refine inherit_bonus hr hw hb.time (edit_small hb h₀.le hu.1).nn hc (sub_neg.mp h₁) ?_
    intro U hU G hG x hC
    exact interval_bonus hG hw hC hb ha hu.1
  exact (sub_neg.mp h₂).not_ge (edit_speed hr hw hc hb h₀.le hu.1 he)
termination_by #W

def strength (t : ℝ) := editSlope (windowSize t) * (t/2)

theorem strength_pos (ht : 0 < t) : 0 < strength t :=
  mul_pos (editSlope_pos (by linarith [window_large t])) (by positivity)

/-- Every unit of edit cost gives a graph-independent gain in logarithmic avoidance. -/
theorem lower (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hc : Costly H w T) :
    (t-rebate t)*T + strength t*rho H w W ≤ Dloss H W w t := by
  have hl := window_lo ht
  have hv : Regime (windowSize t) t :=
    ⟨window_large t,hl.trans (by linarith),le_max_of_le_right (le_max_left _ _)⟩
  have he := interval_bonus hr hw hc hv hl (by linarith)
  rw [show t-t/2 = t/2 by ring] at he
  exact he

theorem avoid (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hc : Costly H w T) :
    survive H W w t ≤ exp (-((t-rebate t)*T + strength t*rho H w W)) := by
  have hp := Profile.safe hr.base ht.le (fun v _ => hw v)
  rw [←log_le_log_iff hp.1 (exp_pos _),log_exp,←neg_le_neg_iff,neg_neg]
  exact lower hr hw ht hc

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

import BendSlope
import DyadLast

/-!
# A uniform strict improvement at nonintegral price thresholds
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

theorem interval_loss {H : Graph V} {W : Finset V} {t T : ℝ}
    (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hc : Costly H w T)
    (ht : Regime K t) (ha : 1/K ≤ a) (ha' : a ≤ t) :
    target t (increment K*(t-a)) T ≤ Dloss H W w t := by
  let F := fun u => Dloss H W w u - target u (increment K*(u-a)) T
  let g := fun u => speed H W w u - (2/(2+rate u 1)*T + increment K*gap T)
  have h₀ : 0 < a := (one_div_pos.mpr ht.pos).trans_le ha
  have hi : 0 ≤ F a := by
    simpa only [F,target,sub_self,mul_zero,zero_mul,add_zero,sub_nonneg] using
      loss hr hw h₀.le hc
  have hd : ∀ u ∈ Set.Icc a t, HasDerivAt F (g u) u := by
    intro u hu
    have hv := h₀.trans_le hu.1
    have hy := (((hasDerivAt_id' u).sub_const a).const_mul (increment K)).mul_const (gap T)
    rw [mul_one] at hy
    exact (Profile.derivative hr.base hv (fun v _ => hw v)).sub
      (((curve_d hv).mul_const T).add hy)
  by_contra! hx
  obtain ⟨u,hu,h₁,h₂⟩ := descending ha' hi (sub_neg.mpr hx) hd
  have hb : Regime K u := ⟨ht.large,ha.trans hu.1,hu.2.trans ht.high⟩
  have he : Tolerant H W w u (increment K*(u-a)) := by
    refine inherit_bound hr hw hb.time (small_at hb h₀.le hu.1).nn hc (sub_neg.mp h₁) ?_
    intro U hU G hG x hC
    exact interval_loss hG hw hC hb ha hu.1
  exact (sub_neg.mp h₂).not_ge (higher hr hw hc hb h₀.le hu.1 he)
termination_by #W

def windowSize (t : ℝ) := max 2 (max t (2/t))

def correction (t : ℝ) := increment (windowSize t) * (t/2)

theorem window_large (t : ℝ) : 2 ≤ windowSize t := le_max_left _ _

theorem window_lo (ht : 0 < t) : 1/windowSize t ≤ t/2 := by
  have hk : 0 < windowSize t := by linarith [window_large t]
  have hh : 2/t ≤ windowSize t := le_max_of_le_right (le_max_right _ _)
  rw [div_le_iff₀ hk]
  linarith only [(div_le_iff₀ ht).mp hh]

theorem correction_pos (ht : 0 < t) : 0 < correction t :=
  mul_pos (increment_pos (by linarith [window_large t])) (by positivity)

/-- The improvement at a nonintegral price is independent of the graph,
its order, and the number of whole units in the price. -/
theorem uniform (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hc : Costly H w T) :
    (t-rebate t)*T + correction t*gap T ≤ Dloss H W w t := by
  have hl := window_lo ht
  have hv : Regime (windowSize t) t :=
    ⟨window_large t,hl.trans (by linarith),le_max_of_le_right (le_max_left _ _)⟩
  have he := interval_loss hr hw hc hv hl (by linarith)
  rw [show t-t/2 = t/2 by ring] at he
  exact he

theorem product (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (ht : 0 < t)
    (hc : Costly H w T) :
    survive H W w t ≤ exp (-((t-rebate t)*T + correction t*gap T)) := by
  have hp := Profile.safe hr.base ht.le (fun v _ => hw v)
  rw [←log_le_log_iff hp.1 (exp_pos _),log_exp,←neg_le_neg_iff,neg_neg]
  exact uniform hr hw ht hc

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap

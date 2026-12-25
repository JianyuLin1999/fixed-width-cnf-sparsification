import EdgePressure
import DyadExpose

/-!
# The sharp weighted bound at every finite time for every graph
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem loss {H : Graph V} {W : Finset V} {t T : ℝ} (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hc : Costly H w T) :
    (t - rebate t) * T ≤ Dloss H W w t := by
  let F := fun u => Dloss H W w u - (u-rebate u)*T
  let g := fun u => speed H W w u - 2/(2+rate u 1)*T
  have h₀ : 0 ≤ F 0 := by
    simpa only [F,rebate0,sub_self,zero_mul,sub_zero] using
      (Profile.safe hr.base le_rfl (fun v _ => hw v)).2
  have he : ContinuousOn F (Set.Icc 0 t) := by
    intro s hs
    have hh := (Profile.safe hr.base hs.1 (fun v _ => hw v)).1
    have hd : ContinuousAt (Dloss H W w) s :=
      ((Profile.rate W w s (okay H)).continuousAt.log hh.ne').neg
    exact (hd.sub ((continuousAt_id.sub
      (rebate_d hs.1).continuousAt).mul continuousAt_const)).continuousWithinAt
  have hd : ∀ u ∈ Set.Ioo 0 t, HasDerivAt F (g u) u :=
    fun u hu => (Profile.derivative hr.base hu.1 (fun v _ => hw v)).sub
      ((curve_d hu.1).mul_const T)
  by_contra! hx
  obtain ⟨u,hu,h₁,h₂⟩ := lastDrop ht h₀ (sub_neg.mpr hx) he hd
  have hb : Exposed H W w u (rebate u) := by
    refine expose hr hw hu.1.le hc (sub_nonneg.mpr (rebate_le hu.1.le)) (sub_neg.mp h₁) ?_
    intro U hU G hG x hC _
    exact loss hG hw hu.1.le hC
  exact (sub_neg.mp h₂).not_ge (pressure hr hw hu.1 hc hb)
termination_by #W

/-- With uncapped costs for singleton and pair tests, no bipartition or
fractional-packing hypothesis is required. -/
theorem weighted (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hc : Costly H w T) :
    survive H W w t ≤ exp (-((t - log (2-exp (-t)))*T)) := by
  have hp := Profile.safe hr.base ht (fun v _ => hw v)
  rw [←log_le_log_iff hp.1 (exp_pos _),log_exp,←neg_le_neg_iff,neg_neg]
  exact loss hr hw ht hc

/-- Direct finite-product form with an explicit lower bound on every cover. -/
theorem independent (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hc : ∀ G, Covers G H → T ≤ ∑ E ∈ G, ∏ v ∈ E, w v) :
    independent_probability W H (fun i => 1-exp (-(t*w i))) ≤
      (2*exp (-t)-exp (-(2*t)))^T := by
  have he : 2*exp (-t)-exp (-(2*t)) = exp (-t)*(2-exp (-t)) := by
    rw [show -(2*t) = -t + -t by ring,exp_add]
    ring
  have hn : 0 < 2-exp (-t) := by linarith [safe_time ht]
  rw [←law_formula,he,Real.rpow_def_of_pos (mul_pos (exp_pos _) hn),
    log_mul (exp_pos _).ne' hn.ne',log_exp]
  exact (weighted hr hw ht (lower hw hc)).trans_eq (by congr 1; ring)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

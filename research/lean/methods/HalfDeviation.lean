import HalfTilt

/-!
# Tilting a fair bit and controlling the log moment under its tilted law
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem tanh_derivative (x : ℝ) : HasDerivAt tanh (1 / cosh x ^2) x := by
  have h := (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [←sq,←sq,cosh_sq_sub_sinh_sq] at h
  rw [show tanh = (fun t => sinh t / cosh t) from funext tanh_eq_sinh_div_cosh]
  exact h

theorem response : Antitone (fun x : ℝ => tanh x - x) := by
  have hd (x : ℝ) : HasDerivAt (fun t => tanh t - t) (1 / cosh x ^2 - 1) x :=
    (tanh_derivative x).sub (hasDerivAt_id' _)
  apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  exact sub_nonpos.mpr (div_le_self (by norm_num) (one_le_pow₀ (one_le_cosh _) (n:=2)))

theorem tilted_cosh (t u : ℝ) :
    log (cosh (t+u)) ≤ log (cosh t) + u*tanh t + u^2/2 := by
  let f := fun x : ℝ => log (cosh x) - (tanh t-t)*x - x^2/2
  let g := fun x : ℝ => (tanh x-x) - (tanh t-t)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((hasDerivAt_cosh x).log (cosh_pos x).ne').sub
      ((hasDerivAt_id' x).const_mul (tanh t-t))
    have h' := h.sub (((hasDerivAt_id' x).pow 2).div_const 2)
    change HasDerivAt f (sinh x / cosh x - (tanh t-t)*1 - (↑(2:ℕ)*x^(2-1)*1)/2) x at h'
    convert h' using 1
    unfold g
    rw [tanh_eq_sinh_div_cosh x]
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hh : f (t+u) ≤ f t := by
    rcases lt_trichotomy (t+u) t with h|h|h
    · obtain ⟨c,hc',hg⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hd x)
      have hn : 0 ≤ g c := sub_nonneg.mpr (response hc'.2.le)
      have ht := (eq_div_iff (sub_pos.mpr h).ne').mp hg
      exact sub_nonneg.mp (ht ▸ mul_nonneg hn (sub_pos.mpr h).le)
    · rw [h]
    · obtain ⟨c,hc',hg⟩ := exists_hasDerivAt_eq_slope f g h hc.continuousOn (fun x _ => hd x)
      have hn : g c ≤ 0 := sub_nonpos.mpr (response hc'.1.le)
      have ht := (eq_div_iff (sub_pos.mpr h).ne').mp hg
      exact sub_nonpos.mp (ht ▸ mul_nonpos_of_nonpos_of_nonneg hn (sub_pos.mpr h).le)
  unfold f at hh
  linarith

def rate (t : ℝ) := t * tanh t - log (cosh t)

theorem rate_bound (t : ℝ) : rate t ≤ t^2/2 := by
  have h := tilted_cosh t (-t)
  simp only [add_neg_cancel,cosh_zero,log_one] at h
  unfold rate
  linarith

end
end Flagship.Containers.Routing.Half

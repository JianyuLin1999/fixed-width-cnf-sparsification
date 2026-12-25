import EdgeWeighted

/-!
# Tangent equality and positive probability of every legal configuration
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def tight (H : Graph V) (W : Finset V) (w : V → ℝ) (t T : ℝ) :=
  survive H W w t = exp (-((t-rebate t)*T))

theorem tight.exposed (he : tight H W w t T)
    (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w T) :
    Exposed H W w t (rebate t) := by
  intro S _
  have hl := weighted (outside_rank hr S) hw ht.le (outside_budget hw hc S)
  rw [show survive H W w t = _ from he]
  apply (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans_eq
  rw [←exp_add,←exp_add]
  unfold rebate
  congr 1
  ring

theorem tight.paid_eq (he : tight H W w t T)
    (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : Costly H w T) :
    (2*T)*survive H W w t = (2 + rate t 1)*paid H W w t w := by
  let F (s : ℝ) := Dloss H W w s - (s-rebate s)*T
  have hf : F t = 0 := by
    unfold F Dloss
    rw [show survive H W w t = _ from he,log_exp]
    ring
  have hm : IsLocalMin F t := by
    apply IsMinOn.isLocalMin (s:=Set.Ioi 0) _ (lt_mem_nhds ht)
    intro s hs
    rw [hf]
    exact sub_nonneg.mpr (loss hr hw (le_of_lt hs) hc)
  have hv := sub_eq_zero.mp (hm.hasDerivAt_eq_zero
    ((Profile.derivative hr.base ht (fun v _ => hw v)).sub ((curve_d ht).mul_const T)))
  have h₁ := (Profile.safe hr.base ht.le (fun v _ => hw v)).1
  have h₂ : 0 < 2 + rate t 1 := by linarith [rate_pos ht zero_le_one]
  rw [speed_eq hr.base ht hw,div_mul_eq_mul_div,div_eq_div_iff h₁.ne' h₂.ne'] at hv
  linarith only [hv]

omit [DecidableEq V] in
theorem point_eq (hw : ∀ v, 0 < w v) (ht : 0 < t) (hc : ∀ X ⊆ W, f X ≤ g X)
    (he : mean W w t g ≤ mean W w t f) (hx : X ⊆ W) : f X = g X := by
  apply (hc X hx).eq_of_not_lt
  intro hl
  apply he.not_gt
  apply mul_lt_mul_of_pos_left _ (exp_pos _)
  exact sum_lt_sum (fun Y hy => mul_le_mul_of_nonneg_left (hc Y (mem_powerset.mp hy))
    (line_nn ht.le (fun i _ => (hw i).le) (mem_powerset.mp hy)))
    ⟨X,mem_powerset.mpr hx,mul_lt_mul_of_pos_left hl
      (prod_pos fun i _ => factor_pos ht (hw i))⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

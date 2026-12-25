import EdgeLedger

/-!
# The total-degree charge under the hereditary comparison
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem degree_log (hb : Based H W) (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (h : Exposed H W w t (rebate t)) (hv : v ∈ W) :
    rebate t * deg H W w v ≤ log (t / rebate t) := by
  have hp := rebate_pos ht
  have h₁ := pin_floor hb hw ht hp.le (rebate_le ht.le) h hv
  have h₂ := pin_ceil hw ht.le h v
  have h₃ := le_of_mul_le_mul_right (h₁.trans h₂)
    (Profile.safe hb ht.le (fun i _ => hw i)).1
  have h₄ := log_le_log (div_pos hp ht) h₃
  rw [log_exp,log_div hp.ne' ht.ne'] at h₄
  rw [log_div ht.ne' hp.ne']
  linarith

theorem degree_cost (hb : 0 < b) (hd : 0 ≤ d)
    (ha : a ≤ exp (-(b*d))*x) : d*a ≤ rate b d*(x-a) := by
  have he := rate_id hb hd
  rw [exp_neg,←div_eq_inv_mul,le_div_iff₀ (exp_pos _)] at ha
  linarith only [mul_le_mul_of_nonneg_left ha (rate_pos hb hd).le,
    congrArg (· * a) he]

theorem global_mean (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (h : Exposed H W w t (rebate t)) :
    mean W w t (fun X => okay H X * globalGap H W w t (blocked H W X)) ≤ 0 := by
  simp only [globalGap,crossCost,mul_sub]
  rw [mean_sub,available_sum,paid_sum]
  apply sub_nonpos.mpr
  refine sum_le_sum fun v _ => ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (degree_cost (rebate_pos ht) (degree_nn hw H W v)
    (pin_ceil hw ht.le h v)) (hw v).le

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

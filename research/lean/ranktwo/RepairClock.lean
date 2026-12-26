import RepairStability

/-!
# The time correction for ordinary Bernoulli draws
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def actual (t q : ℝ) := -log (1-t*q)/q

theorem log_lower (hp : 0 ≤ p) (hu : p < 1) : p+p^2/4 ≤ -log (1-p) := by
  have ha : 0 < 1-p/2 := by linarith
  have hb : 0 < 1-p := by linarith
  have h₁ := log_le_sub_one_of_pos ha
  have h₂ := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h₂
  have h₃ : (1-p)/(1-p/2) ≤ 1-p/2-p^2/4 := by
    rw [div_le_iff₀ ha]
    linarith only [show 0 ≤ p^3 by positivity]
  linarith only [h₁,h₂,h₃]

theorem log_upper (hu : p ≤ 1/2) : -log (1-p) ≤ p + 2*p^2 := by
  have ha : 0 < 1-p := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at hh
  refine hh.trans (sub_le_iff_le_add.mpr ?_)
  rw [←one_div,div_le_iff₀ ha]
  linarith only [mul_nonneg (sq_nonneg p) (show 0 ≤ 1-2*p by linarith)]

theorem actual_lower (ht : 0 < t) (hq : 0 < q) (hu : t*q < 1) :
    t^2*q/4 ≤ actual t q - t := by
  rw [actual,le_sub_iff_add_le,le_div_iff₀ hq]
  linarith only [log_lower (mul_pos ht hq).le hu]

theorem actual_ge (ht : 0 < t) (hq : 0 < q) (hu : t*q < 1) : t ≤ actual t q :=
  sub_nonneg.mp ((by positivity : 0 ≤ t^2*q/4).trans (actual_lower ht hq hu))

theorem actual_upper (hq : 0 < q) (hu : t*q ≤ 1/2) :
    actual t q - t ≤ 2*t^2*q := by
  rw [actual,sub_le_iff_le_add,div_le_iff₀ hq]
  linarith only [log_upper hu]

theorem actual_law (hq : 0 < q) (hu : t*q < 1) (H : Graph V) (W : Finset V) :
    coin W (t*q) (okay H) = survive H W (fun _ => q) (actual t q) := by
  rw [Dyad.bernoulli_law hu,survive,Profile.constant_weight,actual,div_mul_cancel₀ _ hq.ne']

theorem curve_gain (ht : 0 < t) (ha : t ≤ a) :
    (1-exp (-t))*(a-t) ≤ (a-rebate a)-(t-rebate t) := by
  have h₁ : 1 ≤ 2-exp (-t) := by linarith [safe_time ht.le]
  have hp : 0 < 2-exp (-a) := by linarith [safe_time (ht.le.trans ha)]
  have hq := zero_lt_one.trans_le h₁
  have hh := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at hh
  have h₂ := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (a-t)) (exp_pos (-t)).le
  rw [←exp_add,show -t + -(a-t) = -a by ring] at h₂
  have h₃ : (2-exp (-a))/(2-exp (-t)) ≤ exp (-t)*(a-t)+1 := by
    rw [div_le_iff₀ hq]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁
      (mul_nonneg (exp_pos (-t)).le (sub_nonneg.mpr ha))]
  unfold rebate
  linarith only [h₃,hh]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

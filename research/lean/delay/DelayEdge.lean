import DelayGrid

/-!
# The single-edge obstruction at every positive time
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

theorem edge (hr : 1 ≤ r) (ht : 0 < t) (strict : Bool) :
    1-(1-exp (-t))^r ≤ worst r 1 t strict := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simpa only [mul_one,pow_succ',Nat.succ_eq_add_one] using
    box_lower ht (by norm_num : (0:ℝ) ≤ 1) le_rfl i strict

theorem odds_bound (hu : x ≤ 1) (n : ℕ) :
    (1-x)^n*(1-x+n*x) ≤ 1-x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (sub_nonneg.mpr hu) n)) ih
    linarith only [show 0 ≤ n*x^2 by positivity]

theorem half_bound (hr : 2 ≤ r) (ht : 0 < t) (hu : t ≤ log r) :
    exp (-(t/2)) ≤ 1-(1-exp (-t))^r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hc : 0 < (n+1:ℝ) := by positivity
  have hi := (exp_le_exp.mpr hu)
  rw [Nat.cast_succ,exp_log hc] at hi
  have he : 1 ≤ (n+1:ℝ)*exp (-t) := by
    rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
    exact hi
  have hh : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hx := sub_pos.mpr hh
  have hl : (1-exp (-t))^n ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 2*(1-exp (-t)))
    have hm := mul_le_mul_of_nonneg_left
      (show 2*(1-exp (-t)) ≤ 1-exp (-t)+n*exp (-t) by linarith only [he])
      (pow_nonneg hx.le n)
    linarith only [hm,odds_bound hh.le n]
  have h₂ : exp (-(t/2))^2 = exp (-t) := by rw [sq,←exp_add]; ring_nf
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hl hx.le,h₂,sq_nonneg (exp (-(t/2))-1)]

theorem geom (r : ℕ) (t : ℝ) :
    exp t * (1-(1-exp (-t))^r) = ∑ i ∈ range r, (1-exp (-t))^i := by
  have he := geom_sum_mul (1-exp (-t)) r
  rw [sub_right_comm,sub_self,zero_sub,mul_neg] at he
  have hf := congrArg (exp t * ·) he
  rw [mul_neg,mul_left_comm,←exp_add,add_neg_cancel,exp_zero,mul_one] at hf
  linarith only [hf]

theorem sharp_order (hr : 2 ≤ r) (ht : 0 < t) (strict : Bool) :
    exp (min t (log r)/2) ≤ exp t * worst r 1 t strict := by
  have hn := log_pos (show (1:ℝ) < r by exact_mod_cast hr)
  let s := min t (log r)
  have hs : 0 < s := lt_min ht hn
  have hu : s ≤ t := min_le_left _ _
  have h₀ : 0 ≤ 1-exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h₁ : 1-exp (-s) ≤ 1-exp (-t) :=
    sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
  calc
    _ = exp s * exp (-(s/2)) := by rw [←exp_add]; unfold s; ring_nf
    _ ≤ exp s * (1-(1-exp (-s))^r) := mul_le_mul_of_nonneg_left
      (half_bound hr hs (min_le_right _ _)) (exp_pos _).le
    _ ≤ exp t * (1-(1-exp (-t))^r) := by
      rw [geom,geom]
      exact sum_le_sum fun _ _ => pow_le_pow_left₀ h₀ h₁ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (edge (by omega) ht strict) (exp_pos _).le

end
end Flagship.Containers.Routing.Delay

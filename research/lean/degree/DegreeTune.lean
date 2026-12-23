import DegreeBound

/-!
# The short and long contributions at a larger sampling multiple
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

theorem tuned_short (hr : ranked H W m) (hm : 0 < m) (hq : 0 < q)
    (hx : 0 < x) (hx' : x ≤ 1) (ha : 4*(m:ℝ)*q ≤ a*x^2) :
    Pays H W q a (a/((1+x)^2*q)) := by
  have ha' : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ha)
    (sq_nonneg _)
  have hu : 0 < 1-x/2 := by linarith
  have he : Real.exp (x/2)-1 ≤ x/2/(1-x/2) := by
    have hl := Real.exp_bound_div_one_sub_of_interval (by positivity : 0 ≤ x/2)
      (by linarith)
    refine (sub_le_sub_right hl 1).trans_eq ?_
    rw [eq_div_iff hu.ne',sub_mul,div_mul_cancel₀ _ hu.ne']
    ring
  have hh : 1 ≤ (1+x)^2 * (1-x/2)^2 := by
    rw [←mul_pow]
    exact one_le_pow₀ (by nlinarith)
  have hs : x/2/(1-x/2) ≤ (x/2-x^2/4)*(1+x)^2 := by
    rw [div_le_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left hh hx.le]
  refine Pivotal.trade hr hm hq (x:=x/2) (by positivity) (by positivity) ?_
  rw [add_mul,mul_right_comm (a/((1+x)^2*q)),
    show a/((1+x)^2*q)*q = a/(1+x)^2 by field_simp]
  have ht := mul_le_mul_of_nonneg_left (he.trans hs)
    (show 0 ≤ a/(1+x)^2 by positivity)
  rw [show a/(1+x)^2 * ((x/2-x^2/4)*(1+x)^2) = a*(x/2-x^2/4) by field_simp] at ht
  linarith

theorem tuned_long (hm : 0 < m) (hd : Bounded H (m^m))
    (he : ∀ E ∈ H, m < E.card) (hq : 0 < q)
    (hx : 0 < x) (hx' : x ≤ 1) (ha : 4*(m:ℝ)*q ≤ a*x^2) :
    Thin H q a (1/x^2) := by
  have ha' : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ha)
    (sq_nonneg _)
  have h₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₂ : 4*q ≤ a := by nlinarith [pow_le_one₀ hx.le hx' (n:=2)]
  refine from_bound hd he (by positivity) hq.le ha' h₂ ?_
  have h₃ : m * (4*q/a) ≤ x^2 := by rw [←mul_div_assoc,div_le_iff₀ ha']; linarith
  have h₄ : ((m:ℝ) * (4*q/a))^m ≤ x^2 :=
    (pow_le_pow_left₀ (by positivity) h₃ m).trans
      ((pow_le_pow_of_le_one (sq_nonneg x) (pow_le_one₀ hx.le hx') hm).trans_eq (pow_one _))
  rw [Nat.cast_pow,mul_left_comm,←mul_pow]
  exact (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 1/x^2)).trans_eq
    (one_div_mul_cancel (by positivity))

end
end Flagship.Containers.Routing.Degree

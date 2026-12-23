import RoundOdds
import RoundLinear

/-!
# Average prices of singletons and projected tests
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

omit [DecidableEq V] in
theorem denominator (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (S : Finset V) :
    1 + ∑ v ∈ S, q v ≤ ∏ v ∈ S, (k + q v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [sum_insert hv,prod_insert hv]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hs := sum_nonneg (s:=S) fun v _ => hq v
    have hx := mul_le_mul_of_nonneg_left ih (add_nonneg (Nat.cast_nonneg k) (hq v))
    refine le_trans ?_ hx
    nlinarith [hq v]

omit [DecidableEq V] in
theorem pins_one (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (S : Finset V) :
    product (draw q k) S * (∑ v ∈ S, q v) ≤ product q S := by
  have h := product_nn (fun v => (draw_valid hk hq v).1) S
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
    (denominator hk hq S)) h).trans_eq ?_
  unfold product draw
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun v _ =>
    div_mul_cancel₀ _ (by have := hq v;positivity)

theorem proj_mean (hk : 0 < k) (hq : ∀ v, 0 ≤ q v) (hs : S ⊆ W)
    (hc : S.card ≤ k) :
    mean W (draw q k) (fun X => product q (S \ X)) ≤ 3 * product q S := by
  rw [absent_products hs]
  have hx : (1 + 1/(k:ℝ))^S.card ≤ 3 := by
    calc
      _ ≤ Real.exp (1/k)^k := by
        refine (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hc).trans ?_
        exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) k
      _ = Real.exp 1 := by rw [←Real.exp_nat_mul,mul_one_div_cancel (by positivity)]
      _ ≤ _ := Real.exp_one_lt_three.le
  refine (prod_le_prod (g:=fun v => (1 + 1/(k:ℝ)) * q v)
    (fun v _ => add_nonneg (draw_valid hk hq v).1
      (mul_nonneg (sub_nonneg.mpr (draw_valid hk hq v).2) (hq v)))
    (fun v _ => one_coordinate hk hq v)).trans ?_
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right hx (product_nn hq S)

end
end Flagship.Containers.Routing.Rounding

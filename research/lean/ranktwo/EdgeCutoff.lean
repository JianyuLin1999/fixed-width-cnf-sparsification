import EdgeWindow

/-!
# An exact algebraic specification of the critical sampling ratio
-/
namespace Flagship.Containers.Routing.Window.Binary
open Finset Function Fragments Profile Precision Pivotal Real
open scoped Classical FinsetFamily
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H G : Graph V} {W S : Finset V}
variable {a b c k κ p q t x y δ : ℝ}

def test (x : ℝ) := x^6 + 7*x^5 + 21*x^4 + 33*x^3 + 27*x^2 + 9*x - 1

theorem test_increasing (hx : 0 ≤ x) (h : x < y) : test x < test y := by
  unfold test
  linarith only [h,pow_le_pow_left₀ hx h.le 2,pow_le_pow_left₀ hx h.le 3,
    pow_le_pow_left₀ hx h.le 4,pow_le_pow_left₀ hx h.le 5,pow_le_pow_left₀ hx h.le 6]

theorem crosses :
    ∃ x ∈ Set.Icc (86286393/10^9 : ℝ) (86286394/10^9), test x = 0 := by
  apply intermediate_value_Icc (by norm_num : (86286393/10^9 : ℝ) ≤ 86286394/10^9)
    (f:=test) (by unfold test; fun_prop)
  constructor <;> norm_num [test]

def root := crosses.choose

theorem enclosed : root ∈ Set.Icc (86286393/10^9 : ℝ) (86286394/10^9) :=
  crosses.choose_spec.1

theorem root_pos : 0 < root := lt_of_lt_of_le (by norm_num) enclosed.1

theorem at_root : test root = 0 := crosses.choose_spec.2

theorem sign (hx : 0 ≤ x) : 0 ≤ test x ↔ root ≤ x := by
  rw [←at_root]
  constructor
  · exact fun h => le_of_not_gt (fun hh => (test_increasing hx hh).not_ge h)
  intro h
  rcases h.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (test_increasing root_pos.le hl).le

def cutoff := 4 * log (1+root)

theorem cutoff_pos : 0 < cutoff :=
  mul_pos (by norm_num) (log_pos (by linarith [root_pos]))

theorem polynomial (hk : 0 < κ) :
    κ ≤ 4*(κ-Dyad.Exact.rebate κ) ↔ 0 ≤ test (exp (κ/4)-1) := by
  have hb : 0 < 2-exp (-κ) := by linarith [Dyad.Exact.safe_time hk.le]
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr (by linarith : 0 < κ/4))
  have hi : exp κ = exp (κ/4)^4 := by
    rw [←exp_nat_mul]; norm_num; ring
  have hj : exp (3*κ/4) = exp (κ/4)^3 := by
    rw [←exp_nat_mul]; norm_num; ring
  rw [show (κ ≤ 4*(κ-Dyad.Exact.rebate κ)) ↔ Dyad.Exact.rebate κ ≤ 3*κ/4 by
    constructor <;> intro h <;> linarith only [h],
    Dyad.Exact.rebate,log_le_iff_le_exp hb,exp_neg,hi,hj]
  rw [←mul_nonneg_iff_of_pos_left hp]
  field_simp
  unfold test
  constructor <;> intro h <;> linarith only [h]

theorem optimal (hk : 0 < κ) :
    Estimate.{u} 2 κ ↔ cutoff ≤ κ := by
  rw [estimate hk,polynomial hk,sign (sub_nonneg.mpr
    (one_le_exp_iff.mpr (by linarith))),cutoff,←le_div_iff₀' (by norm_num : (0:ℝ) < 4),
    log_le_iff_le_exp (by linarith [root_pos])]
  constructor <;> intro h <;> linarith only [h]

theorem optimal_thin (hk : 0 < κ) : Thin.{u} 2 κ ↔ cutoff ≤ κ :=
  (equivalence hk).2.trans (optimal hk)

end
end Flagship.Containers.Routing.Window.Binary

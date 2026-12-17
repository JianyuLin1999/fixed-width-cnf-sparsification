import ConfidenceSchedule

/-!
# A finite inequality allowing both rank reduction and retry
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem reserve (hx : (32:ℝ) ≤ x) : Real.exp (-(8/x)) + 6/x ≤ 1 := by
  have hp : 0 < x := by linarith
  rw [Real.exp_neg,←le_sub_iff_add_le,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hn : 0 ≤ 1-6/x := by field_simp;linarith
  have hh := Real.add_one_le_exp (8/x)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hn)
  field_simp
  nlinarith

theorem time_budget (hh : 5 ≤ h) (ht : 0 ≤ t) (hu : t ≤ 9*2^h) :
    Real.exp (batch h*(1/2)) * (Real.exp (burden (h-1)-burden h) +
        t*((2:ℝ)^(2^h)/(batch h)^(2^(h-1)+1))) ≤ 1 := by
  obtain ⟨hl,ha,hb⟩ := batch_bounds hh
  have hp : 0 < batch h := by linarith
  have hx : 0 ≤ Real.exp (-(2*(h:ℝ))) := (Real.exp_pos _).le
  rw [mul_add,←Real.exp_add,power_cost hh]
  refine le_trans (add_le_add ?_ ?_) (reserve (radius hh).1)
  · apply Real.exp_le_exp.mpr
    have he := burden_difference hh
    rw [add_div] at he
    linarith
  apply le_trans _ (decay hh)
  have he := (Real.exp_le_exp.mpr (show batch h*(1/2) ≤ 15/4 by linarith)).trans exp_fifteen
  have hq := div_le_div_of_nonneg_left hx (show (0:ℝ) < 4 by norm_num) hl
  refine le_trans (mul_le_mul he (mul_le_mul hu hq (by positivity) (by positivity))
    (by positivity) (by norm_num)) ?_
  apply le_of_eq
  ring

end
end Flagship.Containers.Routing.Precision

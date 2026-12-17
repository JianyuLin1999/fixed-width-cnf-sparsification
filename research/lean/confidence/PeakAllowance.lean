import PeakIntervals

/-!
# Controlling the cost of a retry on the entire horizon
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
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem two_power (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  rw [←mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n

theorem offset_min : 16 ≤ offset := by
  unfold offset
  exact le_add_of_nonneg_left (batch_expense le_rfl (Real.exp_pos _).le _)

theorem interval_tax (hh : 12 ≤ h) (hu : t ≤ horizonCut h) :
    Real.exp (interval h*1) * (Real.exp (margin (h-1)-margin h) +
        t*((2:ℝ)^(2^h)/(interval h)^(2^(h-1)+1))) ≤ 1 := by
  obtain ⟨hl,ha,hb⟩ := interval_bounds hh
  have hp : 0 < interval h := by linarith
  have hj : (12:ℝ) ≤ h := by exact_mod_cast hh
  rw [mul_one,mul_add,←Real.exp_add,interval_bill hh]
  refine le_trans (add_le_add ?_ ?_) (reserve (radius (by omega : 5 ≤ h)).1)
  · apply Real.exp_le_exp.mpr
    have he := margin_difference hh
    rw [add_div] at he
    linarith
  have hq := div_le_self (Real.exp_pos (-(64*(h:ℝ)))).le (show 1 ≤ interval h by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu hq (by positivity)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [horizonCut,←Real.exp_add,←Real.exp_add,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (two_power h) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add]
  exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)

end
end Flagship.Containers.Routing.Precision

import HalfDensity

/-!
# A finite lower bound on the binomial tail, uniform in the size of the row
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


open Real

theorem density_window (m : ℕ) (ht : 0 ≤ t) {u : ℝ} (hu : 0 ≤ u) (d : ℝ) :
    1 ≤ exp (m*rate t+t*d) * rare m ((m-m*tanh t+d)/2)
      + 2 * exp (m*u^2/2 - u*d) := by
  let a := ((m:ℝ)-m*tanh t+d)/2
  let f := fun i => exp (m*rate t+t*d) * small a i
  let g := fun v i => weight m t i * exp (v*fluct m t i-u*d)
  have hf (i : ℕ) : 0 ≤ f i := by unfold f small;split <;> positivity
  have hg (v : ℝ) (i : ℕ) : 0 ≤ g v i := by unfold g weight; positivity
  have hi (i : ℕ) : weight m t i ≤ f i + (g u i + g (-u) i) := by
    have hw : 0 ≤ weight m t i := (exp_pos _).le
    by_cases h : (i:ℝ) ≤ a
    · rcases le_or_gt (fluct m t i) d with h'|h'
      · refine (le_add_of_le_of_nonneg ?_ (add_nonneg (hg _ _) (hg _ _)))
        rw [show f i = exp (m*rate t+t*d) by simp [f,small,h],weight]
        exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left h' ht])
      have he : weight m t i ≤ g u i := le_mul_of_one_le_right hw
        (one_le_exp_iff.mpr (by nlinarith))
      linarith [hf i,hg (-u) i]
    have hx : fluct m t i < -d := by unfold fluct; unfold a at h;linarith
    have he : weight m t i ≤ g (-u) i := le_mul_of_one_le_right hw
      (one_le_exp_iff.mpr (by nlinarith))
    linarith [hf i,hg u i]
  have h := trial_mono hi m
  rw [mass_one,trial_add,trial_add] at h
  have hp : trial m f = exp (m*rate t+t*d) * rare m a := trial_scale _ _ _
  have h₁ : trial m (g u) ≤ exp (m*u^2/2-u*d) := tilt_tail m t u _
  have h₂ : trial m (g (-u)) ≤ exp (m*u^2/2-u*d) := by
    simpa only [neg_sq] using tilt_tail m t (-u) (u*d)
  rw [hp] at h
  exact h.trans (add_le_add le_rfl (by linarith))

theorem rare_lower (hm : 0 < m) (ht : 0 ≤ t) :
    (1/2:ℝ) * exp (-(m*rate t+2*t*√m)) ≤
      rare m (((m:ℝ)-m*tanh t)/2 + √m) := by
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (by positivity)
  have he : (m:ℝ)*(2/√m)^2/2 - 2/√m*(2*√m) = -2 := by
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
    norm_num
  have h := density_window m ht (show (0:ℝ) ≤ 2/√m by positivity) (2*√m)
  rw [he,show ((m:ℝ)-m*tanh t+2*√m)/2 = (m-m*tanh t)/2 + √m by ring,
    show t*(2*√(m:ℝ)) = 2*t*√m by ring] at h
  have hu : exp (-2) ≤ 1/4 := by
    rw [exp_neg,←one_div,show (2:ℝ) = 1+1 by norm_num,exp_add]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [exp_one_gt_d9])
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (rare m _)]
  linarith

end
end Flagship.Containers.Routing.Half

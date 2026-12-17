import ConfidenceRetry

/-!
# One rank drop or one retry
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

omit [DecidableEq V] in
theorem evaluate (W : Finset V) (w : V → ℝ) (a x y z : ℝ) (f : Finset V → ℝ) :
    mean W w a (fun X => x*(y+z*f X)) = x*(y + z*mean W w a f) := by
  have hh := Profile.linear W w a 1 z (fun _ => y) f
  simp only [one_mul,Profile.fixed] at hh
  rw [Profile.times,hh]

theorem step (hw : ∀ v, 0 < w v) (ha : 1 ≤ a) (ht : a ≤ t)
    (large : Valid W w k M C (t-a)) (small : Valid W w d M B₀ (t-a))
    (hs : Real.exp (a*M) * (Real.exp (B₀-C) + t * ((2:ℝ)^k/a^(d+1))) ≤ 1) :
    Valid W w k M C t := by
  intro H hr T h₀ hu hc
  have hp : 0 < a := by linarith
  have hu' : 0 ≤ t-a := by linarith
  have hz : 0 ≤ (2:ℝ)^k/a^(d+1) := by positivity
  rw [survive,show t = a+(t-a) by ring,compose]
  refine le_trans (Profile.monotone hp.le (fun v _ => (hw v).le)
    (fun X _ => two_bounds hr hw hu' h₀ hu hc large small X)) ?_
  rw [evaluate]
  have he := mul_le_mul_of_nonneg_right (sub_le_self t hp.le) hz
  have h₁ := (mul_le_mul_of_nonneg_left (average hr hw ha d) hu').trans he
  have h₂ := (mul_le_mul_of_nonneg_left (add_le_add_right h₁ (Real.exp (B₀-C)))
    (Real.exp_pos (a*M)).le).trans hs
  have h₃ : Real.exp (C-(t-a)*T) ≤ Real.exp (C-t*T) * Real.exp (a*M) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hh : 0 ≤ mean W w a (fun X => okay H X * bill H X d w) := by
    rw [← Profile.fixed W w a 0]
    refine Profile.monotone hp.le (fun v _ => (hw v).le) ?_
    intro X _
    exact mul_nonneg (by unfold okay;split <;> norm_num) (nn hw _)
  simp only [add_sub_cancel]
  apply le_trans (mul_le_mul_of_nonneg_right h₃ (by positivity))
  rw [mul_assoc]
  exact mul_le_of_le_one_right (Real.exp_pos _).le h₂

end
end Flagship.Containers.Routing.Precision

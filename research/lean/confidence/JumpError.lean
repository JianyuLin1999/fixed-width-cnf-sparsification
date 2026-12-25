import JumpZone

/-!
# A common exponential error for the retained list and the remainder
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
def error (m : ℕ) :=
  1+(2:ℝ)^(m+2)+((m:ℝ)+2)*exp (4*delay (m+12))

theorem error_pos (m : ℕ) : 0 < error m := by unfold error; positivity

theorem error_bound (hd : Zone m δ) (ht : 0 ≤ t) (hn : n ≤ m+2) :
    (x+exp (-(t*δ))) + n * exp (4*delay (m+12)+t*δ-t/((m:ℝ)+2)) +
      exp (t*T)*(2^(m+2)*exp (-(t*(T+δ/4)))) ≤ x+error m*exp (-(t*(δ/4))) := by
  have h₁ : exp (-(t*δ)) ≤ exp (-(t*(δ/4))) :=
    exp_le_exp.mpr (by nlinarith [hd.pos])
  have hl : 5*δ/4 ≤ 1/((m:ℝ)+2) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [hd.sum])
  have h₂ : exp (4*delay (m+12)+t*δ-t/((m:ℝ)+2)) ≤
      exp (4*delay (m+12))*exp (-(t*(δ/4))) := by
    rw [←exp_add,exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hl ht
    rw [←mul_div_assoc,←mul_div_assoc,mul_one] at hh
    linarith only [hh]
  have h₃ := mul_le_mul (show (n:ℝ) ≤ (m:ℝ)+2 by exact_mod_cast hn)
    h₂ (exp_pos _).le (by positivity)
  rw [mul_left_comm (exp (t*T)),←exp_add,show t*T+ -(t*(T+δ/4)) = -(t*(δ/4)) by ring]
  unfold error
  linarith only [h₁,h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset

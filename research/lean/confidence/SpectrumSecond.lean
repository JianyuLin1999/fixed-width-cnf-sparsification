import SpectrumUnitLink

/-!
# One finite upper estimate on the entire interval from zero to one
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def unitConstant (i h : ℕ) :=
  ((i:ℝ)+1)^2 + 2*(unitError (i+1) h + i + 2)

theorem unitConstant_pos (i h : ℕ) : 0 < unitConstant i h := by
  unfold unitConstant
  have := unit_error_pos (i+1) h
  positivity

theorem TimeRange.second (hS : TimeRange (i+1) h t ε) (hw : ∀ v, 0 < w v)
    (hr : ranked H W (i+1)) (hc : Costly H w T) (hT : 0 ≤ T) (hu : T ≤ 1) :
    survive H W w t ≤ exp (-(t*T)) +
      (1-exp (-(t*T)))*(exp (-t)*(i + unitConstant i h*exp (-(t*ε)))) := by
  have ht := hS.tp
  have hn := unit_error_pos (i+1) h
  have hp : 0 ≤ 1-exp (-(t*T)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))
  rcases le_total T (1-16*ε) with hx|hx
  · apply (hS.below hw hr hc hT hx).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hp
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold unitConstant
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have h₁ := hS.margin.upper hw hr hS.level hS.dyadic hc (by linarith) hu hS.time hS.late
  rw [Nat.cast_succ] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hS.small_error hn.le
  have h₃ : exp (-(t*T)) ≤ exp (-(t*ε)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hS.tiny]) ht.le))
  have h₄ : exp (-(t*ε)) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (t*ε),hS.long]
  have h₅ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ (i:ℝ)*exp (-t) by positivity)
  have h₆ : (unitError (i+1) h + i) ≤ (1-exp (-(t*T)))*unitConstant i h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show 1/2 ≤ 1-exp (-(t*T)) by linarith) (unitConstant_pos i h).le)
    unfold unitConstant
    linarith only [sq_nonneg ((i:ℝ)+1)]
  have h₇ := mul_le_mul_of_nonneg_right h₆
    (show 0 ≤ exp (-t)*exp (-(t*ε)) by positivity)
  linarith only [h₁,h₂,h₅,h₇]

end
end Flagship.Containers.Routing.Precision.Spectrum

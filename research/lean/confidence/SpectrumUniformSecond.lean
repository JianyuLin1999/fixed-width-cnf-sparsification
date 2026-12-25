import SpectrumUnitLower
import SpectrumSecond

/-!
# Exponential accuracy for the second term, uniformly over all positive prices up to one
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

def unitRate (r : ℕ) := 1 / (256*((r:ℝ)+1)^2) / 128

def startTime (r h : ℕ) :=
  max 6 (max (horizon r 1 (128*unitRate r)) ((4*delay h+8)/unitRate r))

theorem unitRate_pos (r : ℕ) : 0 < unitRate r := by unfold unitRate; positivity

theorem active_time (hh : 12 ≤ h) (hr : r ≤ 2^h) (ht : startTime r h ≤ t) :
    TimeRange r h t (unitRate r) := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp ht
  obtain ⟨hb,hc⟩ := max_le_iff.mp hb
  refine ⟨?_,hr,hh,ha,hb,(div_le_iff₀ (unitRate_pos r)).mp hc⟩
  rw [unitRate,mul_div_cancel₀ _ (by norm_num : (128:ℝ) ≠ 0)]
  exact margin r

theorem TimeRange.ratio (hS : TimeRange (i+1) h t ε) (hT : 0 < T)
    (hu : T ≤ 1) (strict : Bool) :
    |(worst (i+1) T t strict - exp (-(t*T))) / ((1-exp (-(t*T)))*exp (-t)) - i| ≤
      unitConstant i h * exp (-(t*ε)) := by
  have h₁ : 0 < 1-exp (-(t*T)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hS.tp hT)))
  have hp := mul_pos h₁ (exp_pos (-t))
  have h₂ : worst (i+1) T t strict ≤ exp (-(t*T)) +
      (1-exp (-(t*T)))*(exp (-t)*(i + unitConstant i h*exp (-(t*ε)))) :=
    dominate (Nat.succ_pos _) hT hS.tp strict fun _ _ _ hq hr hc =>
      hS.second (fun _ => hq) hr hc hT.le hu
  have h₃ : (i:ℝ)^2/2 * exp (-t) ≤ unitConstant i h * exp (-(t*ε)) := by
    apply mul_le_mul _ _ (exp_pos _).le (unitConstant_pos _ _).le
    · unfold unitConstant
      nlinarith [unit_error_pos (i+1) h,Nat.cast_nonneg (α:=ℝ) i]
    exact exp_le_exp.mpr (by nlinarith [hS.tiny,hS.tp])
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [second_lower hS.tp hT.le hu i strict,mul_le_mul_of_nonneg_left h₃ hp.le]
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith only [h₂]

theorem uniform_second (hh : 12 ≤ h) (hr : i+1 ≤ 2^h)
    (ht : startTime (i+1) h ≤ t) (hT : 0 < T) (hu : T ≤ 1) (strict : Bool) :
    |(worst (i+1) T t strict - exp (-(t*T))) / ((1-exp (-(t*T)))*exp (-t)) - i| ≤
      unitConstant i h * exp (-(t*unitRate (i+1))) :=
  (active_time hh hr ht).ratio hT hu strict

end
end Flagship.Containers.Routing.Precision.Spectrum

import SpectrumUnitUpper

/-!
# An exponentially small singleton discount absorbs the price error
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

structure TimeRange (r h : ℕ) (t ε : ℝ) : Prop where
  margin : Margin r (128*ε)
  dyadic : r ≤ 2^h
  level : 12 ≤ h
  time : 6 ≤ t
  late : horizon r 1 (128*ε) ≤ t
  tail : 4*delay h+8 ≤ t*ε

theorem TimeRange.pos (hS : TimeRange r h t ε) : 0 < ε := by linarith [hS.margin.pos]
theorem TimeRange.tiny (hS : TimeRange r h t ε) : ε ≤ 1/1024 := by linarith [hS.margin.small]
theorem TimeRange.tp (hS : TimeRange r h t ε) : 0 < t := by linarith [hS.time]
theorem TimeRange.long (hS : TimeRange r h t ε) : 12 ≤ t*ε := by linarith [hS.tail,delay_min h]

theorem TimeRange.discount (hS : TimeRange r h t ε) {a : ℝ} (he : t*a = exp (-(t*ε))) :
    0 < a ∧ a ≤ ε ∧ t*a ≤ 1/2 := by
  have hx : 0 < t*a := by rw [he]; exact exp_pos _
  have hp := hS.tp
  have hh : t*a ≤ 1/2 := by
    rw [he,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (t*ε),hS.long]
  exact ⟨pos_of_mul_pos_right hx hp.le,le_of_mul_le_mul_left (by linarith [hS.long]) hp,hh⟩

theorem half_drop (hx : 0 ≤ x) (hu : x ≤ 1) : exp (-x) ≤ 1-x/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith)]

theorem TimeRange.absorb (hS : TimeRange r h t ε) (he : t*a = exp (-(t*ε)))
    (hl : 1/4 ≤ T) (hu : T ≤ 1-16*ε) :
    exp (-(t*(1+a)*T)) + exp (4*delay h-t/(1+a)) ≤ exp (-(t*T)) := by
  obtain ⟨ha,_,ha'⟩ := hS.discount he
  have ht := hS.tp
  have hi : t-t*a ≤ t/(1+a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg ht.le (sq_nonneg a)]
  have hx : 4*delay h-t/(1+a) ≤ -(t*T)+ -(t*ε) + -8 := by
    linarith [hS.tail,hS.long,mul_le_mul_of_nonneg_left hu ht.le]
  have h₀ : exp (-(8:ℝ)) ≤ 1/8 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp 8]
  have h₁ := exp_le_exp.mpr hx
  rw [exp_add,exp_add,←he] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have h₃ : t*a*(1/4) ≤ t*a*T := mul_le_mul_of_nonneg_left hl (by positivity)
  have h₄ := half_drop (show 0 ≤ t*a*(1/4) by positivity) (by linarith)
  have h₅ := (exp_le_exp.mpr (neg_le_neg h₃)).trans h₄
  have h₆ := mul_le_mul_of_nonneg_left h₅ (exp_pos (-(t*T))).le
  rw [←exp_add,show -(t*T)+ -(t*a*T) = -(t*(1+a)*T) by ring] at h₆
  linarith only [h₆,h₂]

end
end Flagship.Containers.Routing.Precision.Spectrum

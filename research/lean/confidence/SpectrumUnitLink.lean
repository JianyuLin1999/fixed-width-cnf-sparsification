import SpectrumDoubled
import SpectrumInterpolate

/-!
# Sharp hit estimates independent of the original cost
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

theorem TimeRange.small_error (hS : TimeRange r h t ε) :
    exp (-(t*(1+128*ε/8))) ≤ exp (-t)*exp (-(t*ε)) := by
  rw [←exp_add]
  exact exp_le_exp.mpr (by linarith [hS.long])

theorem TimeRange.link (hS : TimeRange (i+1) h t ε) (he : t*a = exp (-(t*ε)))
    (hw : ∀ v, 0 < w v) (hr : ranked H W (i+1))
    (hg : Best H W w a G) (hv : v₀ ∈ sites G W) :
    survive (branch H (sites G W) v₀) (W \ sites G W) w t ≤
      exp (-t)*(i + (unitError (i+1) h+2)*exp (-(t*ε))) := by
  have hn := unit_error_pos (i+1) h
  by_cases hx : ∅ ∈ branch H (sites G W) v₀
  · rw [null hx]; positivity
  obtain ⟨ha,ha',hu⟩ := hS.discount he
  have hi := Nat.le_succ i
  have h₁ := (hS.margin.smaller hi).upper hw (Precision.link_rank hr hx)
    hS.level (hi.trans hS.dyadic) (link_price hw hg ha.le hv)
    (by linarith) (by linarith) hS.time ((horizon_rank hi _ _).trans hS.late)
  have h₂ := mul_le_mul (unit_error_mono hi h) hS.small_error (exp_pos _).le hn.le
  have h₃ : exp (-(t*(1-a))) ≤ exp (-t)*(1+3/2*exp (-(t*ε))) := by
    rw [show -(t*(1-a)) = -t+t*a by ring,exp_add,←he]
    exact mul_le_mul_of_nonneg_left (chord (mul_pos hS.tp ha).le (by linarith)) (exp_pos _).le
  linarith only [h₁,h₂,h₃,mul_pos (exp_pos (-t)) (exp_pos (-(t*ε)))]

theorem TimeRange.below (hS : TimeRange (i+1) h t ε) (hw : ∀ v, 0 < w v)
    (hr : ranked H W (i+1)) (hc : Costly H w T) (hT : 0 ≤ T) (hu : T ≤ 1-16*ε) :
    survive H W w t ≤ exp (-(t*T)) +
      (1-exp (-(t*T)))*(exp (-t)*(i + (unitError (i+1) h+2)*exp (-(t*ε)))) := by
  let a := exp (-(t*ε))/t
  have he : t*a = exp (-(t*ε)) := mul_div_cancel₀ _ hS.tp.ne'
  obtain ⟨G,hg⟩ := minimize hr.base w a
  have hh := unit_error_pos (i+1) h
  exact interpolate hw hS.tp.le hT (sites_in _ _) (hS.outside_bound he hw hr hc hg hu)
    (fun _ hv => hS.link he hw hr hg hv) (by positivity)

end
end Flagship.Containers.Routing.Precision.Spectrum

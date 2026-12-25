import SpectrumCompact
import SpectrumIndex
import SpectrumUpper

/-!
# A uniform band whenever the next finite system is infeasible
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

theorem forbidden (hr : 1 ≤ r) (hT : 0 < T) (hh : 12 ≤ h) (hr' : r ≤ 2^h)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (hn : ∀ u, ¬ Relaxed r T δ (n+1) u)
    (ht : 0 < t) (hl : horizon r T δ ≤ t) (strict : Bool) :
    exp (t*T) * worst r T t strict ≤ n + error h n δ t := by
  rw [←le_div_iff₀' (exp_pos _)]
  refine dominate hr hT ht strict ?_
  intro W H q hq hH hc
  rw [le_div_iff₀' (exp_pos _)]
  refine upper (fun _ => hq) hH hh hr' hc hT.le hd hd' ht hl ?_
  intro hp
  obtain ⟨u,hu⟩ := approximate (fun _ => hq) hH hc hT.le (by linarith) hp
  exact hn u hu

def coefficient (h n : ℕ) := (n:ℝ)^2 + n * exp (4*delay h) + 2^n

theorem band (hr : 1 ≤ r) (hT : 0 < T) (hh : 12 ≤ h) (hr' : r ≤ 2^h)
    (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hf : Feasible r T n) (hn : ∀ u, ¬ Relaxed r T δ (n+1) u)
    (ht : 0 < t) (hl : horizon r T δ ≤ t) (strict : Bool) :
    |exp (t*T) * worst r T t strict - n| ≤ coefficient h n * exp (-(t*(δ/4))) := by
  have hu := forbidden hr hT hh hr' hd hd' hn ht hl strict
  have hlo := feasible_lower ht hT strict hf
  have hh' : exp (-(t/4)) ≤ exp (-(t*(δ/4))) :=
    exp_le_exp.mpr (by nlinarith)
  unfold coefficient
  unfold error at hu
  refine abs_le.mpr ⟨?_,?_⟩
  · have hp : (n:ℝ)^2 * exp (-(t/4)) ≤
        ((n:ℝ)^2 + n * exp (4*delay h) + 2^n) * exp (-(t*(δ/4))) :=
      mul_le_mul (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity))
        hh' (exp_pos _).le (by positivity)
    linarith
  linarith [mul_nonneg (sq_nonneg (n:ℝ)) (exp_pos (-(t*(δ/4)))).le]

end
end Flagship.Containers.Routing.Precision.Spectrum

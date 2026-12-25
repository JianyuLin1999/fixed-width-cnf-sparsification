import SpectrumCharge

/-!
# A uniform upper bound from the absence of a separated packing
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

def error (h n : ℕ) (δ t : ℝ) := (n * exp (4*delay h) + 2^n) * exp (-(t*(δ/4)))

theorem simplify_upper (hh : 0 < t) (hd : δ ≤ 1/8) (h n : ℕ) (T : ℝ) :
    exp (t*T) * ((n:ℝ) * (exp (-(t*T)) + exp (4*delay h-t*(T+1-δ))) +
      2^n * exp (-(t*(T+δ/4)))) ≤ n + error h n δ t := by
  have he : exp (t*T) * exp (4*delay h-t*(T+1-δ)) ≤
      exp (4*delay h) * exp (-(t*(δ/4))) := by
    rw [←exp_add,←exp_add]
    apply exp_le_exp.mpr
    nlinarith
  have he' : exp (t*T) * exp (-(t*(T+δ/4))) = exp (-(t*(δ/4))) := by
    rw [←exp_add]; congr 1; ring
  unfold error
  linarith [congrArg ((n:ℝ) * ·) (show exp (t*T) * exp (-(t*T)) = 1 by
    rw [←exp_add,add_neg_cancel,exp_zero]),
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),congrArg ((2:ℝ)^n * ·) he']

theorem upper (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hh : 12 ≤ h)
    (hr' : r ≤ 2^h) (hc : Costly H w T) (hT : 0 ≤ T)
    (hd : 0 < δ) (hd' : δ ≤ 1/8) (ht : 0 < t) (hl : horizon r T δ ≤ t)
    (hn : ¬ Pack H W w T δ (n+1)) :
    exp (t*T) * survive H W w t ≤ n + error h n δ t := by
  obtain ⟨A,ha,_,hb,hm⟩ := cores hw hr hc hd' hn
  refine le_trans ?_ (simplify_upper ht hd' h n T)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine le_trans (pay_list hw hr hh hr' hc ht.le hb) ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity))
    (miss_all hw hr hc hT hd ht hl ha hm)

end
end Flagship.Containers.Routing.Precision.Spectrum

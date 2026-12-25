import SpectrumMaximum

/-!
# A one-sided exponential estimate from a single maximizing panel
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

theorem envelope_lower (hr : 1 ≤ r) (hT : 0 ≤ T) (hk : 1 ≤ k) (ht : 0 < t) (strict : Bool) :
    envelope r k T t ≤ exp (t*T) * worst r T t strict + (k:ℝ)^2 * exp (-(t/4)) := by
  obtain ⟨n,_,hn,u,hu,he⟩ := maximize hr hT hk t
  have hw := fun D => (hu.1 D).1
  have h₁ := varying_events hw ht.le column (column_hits r) hu.column hu.2.1
  have h₂ : survive (model r n) univ u t ≤ worst r T t strict := by
    rcases hT.eq_or_lt with h|h
    · subst T
      rw [zero_worst hr ht]
      refine le_trans ?_ (Profile.fixed univ u t 1).le
      apply Profile.monotone ht.le (fun v _ => hw v)
      intro X _
      unfold okay
      split <;> norm_num
    exact embed hw (model_rank r n) hu.2.2 ht h strict
  have h₃ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ le_rfl)) (exp_pos (t*T)).le
  have h₄ (x : ℝ) : exp (t*T) * exp (-(t*x)) = exp (-(t*(x-T))) := by
    rw [←exp_add]; congr 1; ring
  rw [mul_sum,mul_add,mul_left_comm (exp (t*T)) ((n:ℝ)^2)] at h₃
  simp_rw [h₄,add_sub_cancel_left,show t*((1:ℝ)/4) = t/4 by ring] at h₃
  rw [←he]
  exact h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn) 2) (exp_pos _).le))

end
end Flagship.Containers.Routing.Precision.Spectrum

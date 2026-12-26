import LogRankRecursion
import LogRankExponent

/-!
# Iterating the entropy inequality down to logarithmic time
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem combine_errors (hb : admissible b) (hp : 0 < P) (hx : 0 ≤ x)
    (hd : 0 < d)
    (h₀ : (5/8 - 3*√(d/P)/8)*P*x + 2*y + 2*z ≤ w)
    (h₁ : (1-error b (d/(P/8)))*(P/8)*x ≤ y)
    (h₂ : (1-error b (d/(P/16)))*(P/16)*x ≤ z) :
    (1-error b (d/P))*P*x ≤ w := by
  rw [show d/(P/8) = 8*(d/P) by ring] at h₁
  rw [show d/(P/16) = 16*(d/P) by ring] at h₂
  have he := mul_le_mul_of_nonneg_right (error_step hb (div_pos hd hp)) (mul_nonneg hp.le hx)
  linarith only [he,h₀,h₁,h₂]

theorem bootstrap (hr : ranked H W r) (hq : 0 < q) (hb : admissible b)
    (hx : 0 ≤ x) (hh : Heavy q x H) (n : ℕ) (hl : scale r*q ≤ P) (hp : P < 1)
    (hn : P ≤ 8^n*(scale r*q)) :
    (1-error b (scale r*q/P))*P*x ≤ q*lossAt H W P := by
  have hd := mul_pos (scale_pos r) hq
  induction n generalizing P with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have he := error_base hb (z:=scale r*q/P)
      ((le_div_iff₀ (hd.trans_le hl)).mpr (by linarith))
      ((div_le_one (hd.trans_le hl)).mpr hl)
    have ha := mul_le_mul_of_nonneg_right he (mul_nonneg (hd.le.trans hl) hx)
    unfold lossAt
    linarith only [ha,price hr hq hl hp hh]
  | succ n ih =>
    have hp₀ := hd.trans_le hl
    have hz : 0 < scale r*q/P := div_pos hd hp₀
    have ht := (div_le_one hp₀).mpr hl
    rcases le_or_gt (1/16) (scale r*q/P) with he|he
    · have ha := mul_le_mul_of_nonneg_right (error_base hb he ht) (mul_nonneg hp₀.le hx)
      unfold lossAt
      linarith only [ha,price hr hq hl hp hh]
    have hu : √(scale r*q/P) ≤ 1 := sqrt_le_iff.mpr ⟨one_pos.le,by simpa⟩
    have hv : scale r*q ≤ P*√(scale r*q/P)^2 := by
      rw [sq_sqrt hz.le,mul_div_cancel₀ _ hp₀.ne']
    have hs := entropy_recursion hr hq hp₀ hp (sqrt_pos.mpr hz) hu hv hx hh
    rw [pow_succ] at hn
    rw [div_lt_iff₀ hp₀] at he
    exact combine_errors hb hp₀ hx hd hs
      (ih (P:=P/8) (by linarith) (by linarith) (by linarith))
      (ih (P:=P/16) (by linarith) (by linarith) (by linarith))

end
end Flagship.Containers.Routing.Erasure

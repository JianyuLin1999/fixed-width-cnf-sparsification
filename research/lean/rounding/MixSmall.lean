import MixTransport

/-!
# Independent words have vanishing density
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable [NeZero r]
variable {E X : Finset (Word r m)}

theorem small_independent (hh : free (family r m k) X) :
    (k:ℝ)^2 * X.card ≤ (r:ℝ)^2 * m * Fintype.card (Word r m) := by
  rcases X.eq_empty_or_nonempty with he|hx
  · rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨d,h₁,h₂,h₃⟩ := distance_function hh hx
  have h₄ := average_distance h₃
  have h₅ : Dual.avg (fun x => (d x - Dual.avg d)^2) ≤ m := by
    rw [centered]
    linarith [cube_variance d h₁]
  rw [Dual.avg,div_le_iff₀ (by positivity)] at h₅
  have h₆ : (X.card:ℝ)*(Dual.avg d)^2 ≤ (m:ℝ)*Fintype.card (Word r m) := by
    refine le_trans ?_ h₅
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X) (by intros; positivity))
    have hh' := sum_congr (show X = X from rfl) (fun x hx' =>
      show (d x - Dual.avg d)^2 = (Dual.avg d)^2 by rw [h₂ x hx',zero_sub,neg_sq])
    rw [hh',sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ 2)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₆ (sq_nonneg (r:ℝ))]

theorem density {X : Finset (Word r (n^3))} (hn : 0 < n)
    (hh : free (family r (n^3) (n^2)) X) :
    (X.card:ℝ) ≤ (r:ℝ)^2 / n * Fintype.card (Word r (n^3)) := by
  have hs := small_independent hh
  push_cast at hs
  have h : (0:ℝ) < n := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  apply (mul_le_mul_iff_right₀ (pow_pos h 3)).mp
  linarith only [hs]

end
end Flagship.Containers.Routing.Rounding.Mixture

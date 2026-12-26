import SplitLoss

/-!
# Conversion of incidence bounds to a recursive coefficient
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

def factor (x : ℝ) := min ((1+x)/2) (x-1/4)

theorem factor_pos (hx : 1 ≤ x) : 0 ≤ factor x := by
  unfold factor
  exact le_min (by linarith) (by linarith)

theorem factor_low (hx : x ≤ 3/2) : factor x = x-1/4 :=
  min_eq_right (by linarith : x-1/4 ≤ (1+x)/2)

theorem factor_high (hx : 3/2 ≤ x) : factor x = (1+x)/2 :=
  min_eq_left (by linarith : (1+x)/2 ≤ x-1/4)

theorem factor_bound (hx : 1 ≤ x) (ha : a ≤ C) (hb : b ≤ C)
    (hc : 0 ≤ C) (he : (2-x)*b ≤ C/2) : a+x*b ≤ factor x * (2*C) := by
  rcases le_total (3/2) x with hx'|hx'
  · rw [factor_high hx']
    linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ x)]
  rw [factor_low hx']
  have hu : x*b ≤ (2*x-3/2)*C := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 2-x)
    have h₁ : 0 ≤ (x-1)*(3-2*x) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ x),mul_nonneg h₁ hc]
  linarith

theorem Family.coefficient (h : Family W w f T) (p : Match f J P Q)
    (hi : i ∈ J) (hip : i ∉ P) (hiq : i ∉ Q)
    (ha : (P.card:ℝ) ≤ C) (hb : (Q.card:ℝ) ≤ C)
    (hc : ∀ R, RowAt f Q R → (R.card:ℝ) ≤ C/2) :
    (J.card:ℝ) ≤ factor (extra W w f J P) * (2*C) := by
  have hn := (Nat.cast_nonneg _).trans ha
  exact (h.sides p).trans (factor_bound (h.gain p.first) ha hb hn
    (h.loss p hi hip hiq (by positivity) hc))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

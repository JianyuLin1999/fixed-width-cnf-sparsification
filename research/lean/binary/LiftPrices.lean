import LiftAlphabet
import PricedAlphabet

/-!
# An exponentially small cost in the logarithm of the block size
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

theorem single_bit (K : ℕ) (hl : 4 ≤ l) :
    let q := spreadPrice (l^4) K / (↑(((l^4)^K)^2) : ℝ)
    let h := (↑((l^4)^(K+2)) : ℝ)
    q*(4*h) < 1/2 ∧ 1 < (1-q*(4*h))*Real.exp (1/(l:ℝ)) := by
  dsimp only
  have h₀ : 4 ≤ (l:ℝ) := by exact_mod_cast hl
  have h₁ : 0 < (l:ℝ) := by linarith
  have he : spreadPrice (l^4) K / (↑(((l^4)^K)^2) : ℝ) *
      (4*(↑((l^4)^(K+2)) : ℝ)) = 4/(l:ℝ)^12 := by
    unfold spreadPrice
    push_cast
    rw [pow_add]
    field_simp
  rw [he]
  have hh : (l:ℝ)^2 ≤ (l:ℝ)^12 := pow_le_pow_right₀ (by linarith) (by decide)
  have ha : (l:ℝ)^3 ≤ (l:ℝ)^12 := pow_le_pow_right₀ (by linarith) (by decide)
  have hb : 4/(l:ℝ)^12 < 1/2 := by field_simp; nlinarith
  refine ⟨hb,lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (show 0 ≤ 1-4/(l:ℝ)^12 by linarith))⟩
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (show 16 ≤ (l:ℝ)^2 by nlinarith) h₁.le]

theorem relative_loss (hδ : 0 < δ) (hK : (4*(K:ℝ)+7)/δ ≤ l)
    (hl : 2 ≤ l) :
    let h := ((l:ℝ)^4)^(K+2)
    let a := ((l:ℝ)^4)^K
    2*((2*(K:ℝ)+2)*(1/(l:ℝ)^3*h)) + a*(l:ℝ)^4 + 1 +
      (l:ℝ)^2*(1/(l:ℝ)^3*h) ≤ δ*h := by
  have hn : 2 ≤ (l:ℝ) := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  have hA : 1 ≤ ((l:ℝ)^4)^K * (l:ℝ)^4 := by
    have h₁ : 1 ≤ (l:ℝ)^4 := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₁) h₁
  have hc : 2*(2*(K:ℝ)+2)/(l:ℝ)^3 + 2/(l:ℝ)^4 + 1/l ≤ δ := by
    have hb := one_div_le_one_div_of_le hp (show (l:ℝ) ≤ (l:ℝ)^3 by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ l by linarith) (by decide : 1 ≤ 3))
    have he := one_div_le_one_div_of_le hp (show (l:ℝ) ≤ (l:ℝ)^4 by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ l by linarith) (by decide : 1 ≤ 4))
    have ha : (4*(K:ℝ)+7)/l ≤ δ := (div_le_iff₀ hp).mpr
      (by linarith only [(div_le_iff₀ hδ).mp hK])
    simp only [div_eq_mul_inv,one_mul] at ha he hb ⊢
    linarith only [ha,he,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(2*(K:ℝ)+2))]
  let h := ((l:ℝ)^4)^(K+2)
  have he : 2*((2*(K:ℝ)+2)*(1/(l:ℝ)^3*h)) + 2*(((l:ℝ)^4)^K * (l:ℝ)^4) +
      (l:ℝ)^2*(1/(l:ℝ)^3*h) = (2*(2*(K:ℝ)+2)/(l:ℝ)^3 + 2/(l:ℝ)^4 + 1/l)*h := by
    unfold h
    rw [pow_add]
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by unfold h; positivity : 0 ≤ h))
  rw [← he]
  linarith only [hA]

end
end Flagship.Binary.Lift

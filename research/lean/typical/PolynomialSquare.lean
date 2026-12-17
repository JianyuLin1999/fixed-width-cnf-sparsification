import TwinStep

/-!
# A short-marginal proof of approximate positivity on long samples
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


theorem square_lower (A : Finset (Point n)) (i : ℕ) (φ ψ : Point n → ℝ) (x : ℝ) :
    2*x*pairing A i φ ψ ≤ pairing A i ψ ψ + x^2*pairing A i φ φ := by
  unfold pairing
  rw [←law_mul,←law_mul]
  have hadd (f g : Point n → ℝ) : law A i f + law A i g = law A i (fun X => f X + g X) := by
    simp only [law,avg_add]
  rw [hadd]
  exact law_mono fun X _ => by nlinarith [sq_nonneg (ψ X-x*φ X)]

theorem price_square (hn : 0 < n) (ha : Uniform A j) (hi : i+1 < j) (hd : 0 ≤ d)
    (hm : Mixed H A r t d) (ht : r+1+r ≤ t) (hj : t ≤ j)
    (hq : ∀ S, |ψ S| ≤ bill j t) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2*x*follows A i (expansion ψ (r+1)) (expansion ψ (r+1)) ≤
      twin A i (expansion ψ (r+1)) + x^2*pairing A i (expansion ψ (r+1)) (expansion ψ (r+1)) +
      10*bill j t^4*d := by
  have hz := bill_one j t
  have hb : 0 ≤ bill j t := by linarith
  have hl := next_test ha (by omega : i < j) hd hm ht hb hb (fun S _ => hq S) hq
  have hv := next_test ha (by omega : i < j) hd hm ht (by positivity : 0 ≤ 2*bill j t^2)
    hb (fun S _ => fitted_bound (H:=H) hn hz (bill_pow (by omega : r ≤ t) hj) hq S) hq
  have hu := twin_test ha hi hd hm ht hb hq
  have hs := square_lower A i (expansion ψ (r+1)) (predict H ψ r) x
  have he : bill j t*(2*(bill j t*(bill j t*d))) ≤ 2*bill j t^4*d := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide : 3 ≤ 4)) hd]
  have h₁ := mul_le_mul_of_nonneg_left ((abs_le.mp hl).2.trans he)
    (show 0 ≤ 2*x by positivity)
  have h₂ := (abs_le.mp hv).1
  have h₃ := (abs_le.mp hu).1
  unfold predict at *
  linarith only [hs,h₁,h₂,h₃,he,mul_le_mul_of_nonneg_right hx'
    (by positivity : 0 ≤ bill j t^4*d)]

end
end Typical.Survival

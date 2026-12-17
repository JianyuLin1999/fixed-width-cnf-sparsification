import TwinError

/-!
# Positivity for a pair of alternate extensions of a long prefix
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


theorem local_square (hn : 0 < n) (hr : Ranked h F) (hh : 0 < h) (ha : Uniform A j)
    (ha' : 0 ≤ a) (ha'' : a ≤ 1/2) (hd : 0 ≤ d)
    (hm : ∀ r, Mixed H A r t d) (hj : t ≤ j)
    (ht : 2*(h*u)+h ≤ t) (hu' : 0 < u) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d)
    (hi : i+1 < j) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2*x*law A (i+1) (val F) ≤ twin A i (val F) + x^2 * law A i (val F) + 42*bill j t^4*d := by
  let r := h*u-1
  have he : r+1 = h*u := by unfold r;have := Nat.mul_pos hh hu';omega
  have hp := faithful hr hh ha ha' ha'' hd (hm h) hj (by omega) hu hl
  have hs := price_square hn ha hi hd (hm r) (by omega) hj
    (restricted_bound F (by omega : r+1 ≤ t) hj) hx hx'
  rw [restricted_eq,he] at hs
  have h₁ := hp.follow i
  have h₂ := hp.self ha (by omega : i < j)
  have h₃ := hp.twin_error i
  rw [val_follows ha (by omega : i < j)] at h₁
  rw [val_self] at h₂
  have hz := bill_one j t
  have h₄ : 8*bill j t^3*d ≤ 8*bill j t^4*d := by
    have hb := zero_le_one.trans hz
    gcongr
    norm_num
  have hm₁ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).1 (by positivity : 0 ≤ 2*x)
  have hm₂ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 (sq_nonneg x)
  have hb₁ := zero_le_one.trans hz
  have h₅ : 0 ≤ 8*bill j t^3*d := by positivity
  have h₆ : x^2 ≤ 1 := pow_le_one₀ hx hx'
  linarith only [hs,hm₁,hm₂,(abs_le.mp h₃).2,h₄,mul_le_of_le_one_left h₅ hx',
    mul_le_of_le_one_left h₅ h₆]

end
end Typical.Survival

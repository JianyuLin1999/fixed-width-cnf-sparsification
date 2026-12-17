import RestoringEdges

/-!
# An explicit upper budget for the mean cost of restoring deleted edges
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
open Function
variable {k : ℕ} {v w : Fin n} {f : Fin n → Fin k}


def allowance (n : ℕ) (Z : ℝ) (x : ℝ) := (n:ℝ)^2/Z+2*n+(1/n:ℝ)*x^2

theorem Precise.pair_count (hp : Precise 2 j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hj : 2 ≤ j) :
    ((layer 2 H).card:ℝ) ≤ (n:ℝ)^2/4 + (n:ℝ)^2/Z ∧
      ((layer 2 H).card:ℝ) ≤ (n:ℝ)^2 := by
  have hz' : 0 < Z := by linarith
  have hl := hp.1.fine le_rfl hj hn
  have he : ideal n 2 0 2 = (n:ℝ)^2/4 := by
    rw [ideal,volume_root (by decide : 0 < 2),Nat.choose_self]
    norm_num [Nat.factorial]
    ring
  rw [he] at hl
  have hs := mul_le_mul_of_nonneg_left (inv_cube hz).1 (sq_nonneg (n:ℝ))
  have hh := mul_le_mul_of_nonneg_left (inv_cube hz).2 (sq_nonneg (n:ℝ))
  rw [div_eq_mul_inv ((n:ℝ)^2) Z]
  constructor <;>
    linarith only [hl,hs,hh,sq_nonneg (n:ℝ),show 0 ≤ (n:ℝ)^2*Z⁻¹ by positivity]

theorem Precise.allow (hp : Precise 2 j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hj : 2 ≤ j) (hk : 0 < k)
    (hm : (n:ℝ)^2/4/k ≤ m+1) (f : Coloring n k) :
    ((frozen H f).card:ℝ) ≤ m+allowance n Z (drift H f) := by
  have hz' : 0 < Z := by linarith
  have h₁ := div_le_div_of_nonneg_right (hp.pair_count hz hn hj).1
    (Nat.cast_nonneg (α:=ℝ) k)
  rw [add_div] at h₁
  have h₂ := div_le_self (by positivity : 0 ≤ (n:ℝ)^2/Z) (by exact_mod_cast hk : (1:ℝ) ≤ k)
  have h₃ : drift H f ≤ (n:ℝ)+(1/n:ℝ)*drift H f^2 := by
    field_simp
    nlinarith [sq_nonneg (drift H f-n)]
  have h₄ : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold allowance
  unfold drift at *
  linarith only [h₁,h₂,h₃,h₄,hm]

theorem allowance_mean (hp : Precise 2 j Z H) (hz : 256 ≤ Z) (hz' : Z ≤ (n:ℝ))
    (hn : 0 < n) (hj : 2 ≤ j) (hk : 0 < k) :
    (avg univ fun f : Coloring n k => allowance n Z (drift H f)) ≤ 4*(n:ℝ)^2/Z := by
  have he : 0 < Z := by linarith
  unfold allowance
  rw [avg_add,avg_const (palette hk),avg_mul]
  have hh := mul_le_mul_of_nonneg_left ((color_variance hk H).trans (hp.pair_count hz hn hj).2)
    (by positivity : 0 ≤ (1/n:ℝ))
  have hs : (n:ℝ) ≤ (n:ℝ)^2/Z := (le_div_iff₀ he).mpr (by nlinarith)
  rw [show (1/n:ℝ)*(n:ℝ)^2 = (n:ℝ) by field_simp] at hh
  rw [mul_div_assoc 4]
  linarith only [hs,hh]

end
end Typical.Survival

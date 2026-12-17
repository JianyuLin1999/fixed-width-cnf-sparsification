import MoonLadder

/-!
# Solving the perturbed recurrence without dividing by any survival fraction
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
variable {f : ℕ → ℝ}


def line (y q : ℝ) (i : ℕ) := y-i*q
def envelope (y q : ℝ) (j : ℕ) := ∏ i ∈ range j, line y q i

theorem Ladder.tangent (h : Ladder j y q e f) (hi : i+1 < j)
    (hl : 0 ≤ line y q i) (hu : line y q i ≤ 1) :
    (i:ℝ) * (line y q (i+1)*f (i+1)-f (i+2)) ≤
      ((i:ℝ)+1)*line y q i * (line y q i*f i-f (i+1))+((i:ℝ)+2)*e := by
  have hs := h.step i hi _ hl hu
  unfold line at *
  rw [Nat.cast_succ]
  linarith only [hs]

theorem curve_slack (hi : 1 ≤ i) (he : 0 ≤ e) :
    ((i:ℝ)+1)*(5*((i:ℝ)+1)^2*e)+((i:ℝ)+2)*e ≤
      (i:ℝ)*(5*((i:ℝ)+2)^2*e) := by
  have ht : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hp : ((i:ℝ)+1)*(5*((i:ℝ)+1)^2)+((i:ℝ)+2) ≤
      (i:ℝ)*(5*((i:ℝ)+2)^2) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hp he]

theorem Ladder.local_error (h : Ladder j y q e f) (he : 0 ≤ e)
    (hl : ∀ i < j, 0 ≤ line y q i ∧ line y q i ≤ 1) (hi : i < j) :
    line y q i*f i - f (i+1) ≤ 5*((i:ℝ)+1)^2*e := by
  induction i with
  | zero =>
    rw [h.init,line,Nat.cast_zero]
    linarith only [h.single,he]
  | succ i ih =>
    by_cases hj : i = 0
    · subst i
      unfold line
      norm_num
      linarith only [h.double,he]
    obtain ⟨hl',hu⟩ := hl i (by omega)
    have hh := h.tangent hi hl' hu
    have hw := mul_le_mul_of_nonneg_left (ih (by omega)) hl'
    have hg := (mul_le_of_le_one_left (by positivity : 0 ≤ 5*((i:ℝ)+1)^2*e) hu)
    have hz : 0 < (i:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hz
    refine hh.trans ?_
    rw [mul_assoc,Nat.cast_succ,show (i:ℝ)+1+1 = i+2 by ring]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hw.trans hg) (by positivity))
      le_rfl).trans (curve_slack (by omega) he)

theorem Ladder.lower (h : Ladder j y q e f) (he : 0 ≤ e)
    (hl : ∀ i < j, 0 ≤ line y q i ∧ line y q i ≤ 1) (hi : i ≤ j) :
    envelope y q i ≤ f i + 5*(i:ℝ)^3*e := by
  induction i with
  | zero => simp [envelope,h.init]
  | succ i ih =>
    obtain ⟨hl',hu⟩ := hl i hi
    have h₁ := mul_le_mul_of_nonneg_right (ih (by omega)) hl'
    have h₂ := mul_le_of_le_one_right (by positivity : 0 ≤ 5*(i:ℝ)^3*e) hu
    have h₃ : (i:ℝ)^3+((i:ℝ)+1)^2 ≤ ((i:ℝ)+1)^3 := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    rw [envelope,prod_range_succ,Nat.cast_succ]
    unfold envelope at h₁
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ he,h.local_error he hl hi]

end
end Typical.Survival

import PolynomialSquare

/-!
# Uniform approximation over all subcliques and two-point observations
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


def restricted (F : Finset (Point n)) (s : ℕ) (Y : Point n) :=
  if Y.card < s then diff (val F) Y else 0

theorem restricted_eq (F : Finset (Point n)) (s : ℕ) :
    expansion (restricted F s) s = trunc F s := by
  funext X
  exact sum_congr rfl fun Y hy => if_pos (mem_short.mp hy).2

theorem restricted_bound (F : Finset (Point n)) (hs : s ≤ t) (hj : t ≤ j) (Y : Point n) :
    |restricted F s Y| ≤ bill j t := by
  rw [restricted]
  split
  · rename_i h
    exact (diff_bound _ _).trans (bill_pow (h.le.trans hs) hj)
  rw [abs_zero]
  exact zero_le_one.trans (bill_one _ _)

structure Faithful (A : Finset (Point n)) (φ ψ : Point n → ℝ) (e : ℝ) : Prop where
  controls : ∃ p : Point n → ℝ, (∀ B ∈ A, 0 ≤ p B) ∧ avg A p ≤ e ∧
    ∀ B ∈ A, ∀ X ⊆ B, ∀ Y ⊆ B, |φ X * φ Y - ψ X * ψ Y| ≤ p B

theorem faithful (hr : Ranked h F) (hh : 0 < h) (ha : Uniform A j)
    (ha' : 0 ≤ a) (ha'' : a ≤ 1/2) (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u+h ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    Faithful A (trunc F (h*u)) (val F) (8*bill j t^3*d) := by
  let p := fun B => ¬Light H F h a B ∨ witness F h u B
  let b := bill j t
  have hb : 1 ≤ b := bill_one j t
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hw : avg A (fun B => flag (p B)) ≤ 4*b*d :=
    witness_rare hr ha ha' ha'' hd hm hj (by omega) hu hl
  refine ⟨fun B => 2*b^2*flag (p B),fun B _ => mul_nonneg (by positivity) (flag_nn _),?_,?_⟩
  · rw [avg_mul]
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*b^2)).trans_eq (by unfold b;ring)
  intro B hB X hx Y hy
  change _ ≤ 2*b^2*flag (p B)
  by_cases hP : p B
  · rw [flag_yes hP,mul_one]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have h₁ (S : Point n) (hs : S ⊆ B) : |trunc F (h*u) S| ≤ b :=
      trunc_bill F ((card_le_card hs).trans_eq (ha B hB)) (by omega)
    have h₂ (S : Point n) : |val F S| ≤ b := by
      rw [val,abs_of_nonneg (flag_nn _)]
      exact (flag_le _).trans hb
    exact (add_le_add (mul_le_mul (h₁ X hx) (h₁ Y hy) (abs_nonneg _) hb')
      (mul_le_mul (h₂ X) (h₂ Y) (abs_nonneg _) hb')).trans_eq (by ring)
  have h : ¬ witness F h u B := fun h => hP (Or.inr h)
  rw [flag_no hP,mul_zero,trunc_eq hr hh hx h,trunc_eq hr hh hy h,sub_self,abs_zero]

end
end Typical.Survival

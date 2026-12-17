import SingleMarginal

/-!
# Survival when the expected number of deleted pairs is exponentially small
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


def expectedHits (p : ℝ) (j : ℕ) := p * j.choose 2

theorem count_identity (n j m : ℕ) :
    expectedHits (available n m) j = m * pinPrice n j 2 := by
  rw [expectedHits,pin_formula,show factor 2 = 2 by norm_num [factor,Nat.choose_self],
    show Nat.factorial 2 = 2 by decide,Nat.cast_ofNat,available]
  ring

theorem Precise.sparse_upper (hp : Precise 2 j Z H) (hz : 256 ≤ Z) (hj : 2 ≤ j)
    (hn : 0 < n) (he : (layer j H).Nonempty) (m : ℕ) :
    survivor H j m ≤ Real.exp (-((1-8*Z⁻¹)*expectedHits (available n m) j)) := by
  have hp' : 0 ≤ pinPrice n j 2 := div_nonneg (by positivity) (ideal_pos hn _ _ _).le
  have hz' : 0 < Z := by linarith
  have hb : Z⁻¹ ≤ 1/8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hZ : 0 ≤ 1-8*Z⁻¹ := by linarith
  have ht : (1-8*Z⁻¹) * pinPrice n j 2 * (layer 2 H).card ≤ j.choose 2 := by
    have hv := (inv_cube hz).1
    have hc : (1-8*Z⁻¹) * (1+2*(Z^3)⁻¹) ≤ 1 := by
      nlinarith [show 0 ≤ (Z^3)⁻¹ by positivity,show 0 ≤ Z⁻¹ by positivity]
    apply (mul_le_mul_of_nonneg_left (hp.1.fine le_rfl hj hn) (mul_nonneg hZ hp')).trans
    rw [←mul_assoc,mul_right_comm (1-8*Z⁻¹)]
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp' hc) (ideal_pos hn _ _ _).le).trans
    rw [pinPrice,div_mul_cancel₀ _ (ideal_pos hn _ _ _).ne']
  obtain ⟨F,hF,hc,hs⟩ := repeat_ban (Subset.refl (layer j H)) hj ht m
  rw [count_identity,mul_left_comm]
  exact (minimizer_le hF hc j).trans ((div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr he))).mpr hs)

theorem mean_small (hp : 0 ≤ p) (j : ℕ) :
    0 ≤ expectedHits p j ∧ expectedHits p j ≤ p*j^2 := by
  unfold expectedHits
  exact ⟨by positivity,mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow j 2) hp⟩

theorem mean_limits (hp : 0 ≤ p) (hu : p*j ≤ 1/2) :
    1-expectedHits p j ≤ envelope 1 p j ∧
      envelope 1 p j ≤ Real.exp (-expectedHits p j) := by
  induction j with
  | zero => norm_num [expectedHits,envelope]
  | succ j ih =>
    rw [Nat.cast_succ] at hu
    obtain ⟨h₁,h₂⟩ := ih (by linarith)
    have he : expectedHits p (j+1) = expectedHits p j + j*p := by
      rw [expectedHits,expectedHits,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
      ring
    have hl : 0 ≤ line 1 p j := by unfold line;linarith
    rw [he,neg_add,Real.exp_add,envelope,prod_range_succ]
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hl)
      unfold line
      linarith [mul_nonneg (mean_small hp j).1 (by positivity : 0 ≤ j*p)]
    exact mul_le_mul h₂ (Real.one_sub_le_exp_neg _) hl (Real.exp_pos _).le

end
end Typical.Survival

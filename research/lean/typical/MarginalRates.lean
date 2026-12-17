import PinQuotient

/-!
# Relative errors for both ordinary and pinned layers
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


theorem Accurate.fine (ha : Accurate j h a H) (hi : i ≤ h) (hj : i ≤ j) (hn : 0 < n) :
    ((layer i H).card:ℝ) ≤ (1+2*a)*ideal n 2 0 i := by
  have hr := (abs_le.mp ha.root).2
  have hs := (abs_le.mp (ha i hi).sizes).1
  rw [Nat.add_sub_of_le hj, mul_assoc a] at hs
  have hp := ideal_pos hn 2 i (j-i)
  have hl := ideal_split n 2 i (j-i)
  rw [Nat.add_sub_of_le hj] at hl
  have hc := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (j.choose i))
  rw [mul_sub,mul_left_comm _ a,← hl] at hc
  apply le_of_mul_le_mul_left _ hp
  linarith only [hc,hs]

theorem ratio_error (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/4) :
    Real.exp b * (1+a) ≤ (1+8*b)*(1-a) := by
  have hb' := ha.trans hab
  have hu : Real.exp b ≤ 1+2*b := by
    apply (Real.exp_bound_div_one_sub_of_interval hb' (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  apply (mul_le_mul hu (show 1+a ≤ 1+b by linarith) (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (show 1-b ≤ 1-a by linarith)
    (by positivity : 0 ≤ 1+8*b))
  nlinarith

theorem inv_cube (hz : 256 ≤ Z) : (Z^3)⁻¹ ≤ Z⁻¹ ∧ Z⁻¹ ≤ 1/4 := by
  have ho : 1 ≤ Z := by linarith
  have hp : 0 < Z := by linarith
  rw [← one_div Z]
  exact ⟨by rw [one_div];exact inv_anti₀ hp (le_self_pow₀ ho (by decide)),
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem Precise.pin (hp : Precise h j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hy : Y.card ≤ h) :
    ((pinned H j Y).card:ℝ) ≤
      (1+8*Z⁻¹) * unitPrice n j Y.card * (layer j H).card := by
  have hZ : 0 < Z := by linarith
  have hu : 0 ≤ unitPrice n j Y.card := by unfold unitPrice factor; positivity
  by_cases he : (pinned H j Y).Nonempty
  · obtain ⟨hY,hj⟩ := pin_present he
    apply (Nat.cast_le.mpr (pin_grows H j Y)).trans
    apply (hp.2 Y.card hy Y hY).trans
    rw [pin_price hn hj,←mul_assoc,←mul_assoc]
    obtain ⟨hx,hy'⟩ := inv_cube hz
    have hr := ratio_error (by positivity) hx hy'
    have hi : 0 ≤ pinPrice n j Y.card := (ideal_pos hn 2 0 _).le |> fun hI => div_nonneg (by positivity) hI
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hi)
      (ideal_pos hn _ _ _).le).trans
    have hlo : (1-(Z^3)⁻¹)*ideal n 2 0 j ≤ (layer j H).card := by
      linarith only [(abs_le.mp hp.1.root).1]
    rw [mul_right_comm (1+8*Z⁻¹),mul_assoc _ (1-(Z^3)⁻¹)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pin_nominal _ _ _) (by positivity)) hlo
      (mul_nonneg (by linarith) (ideal_pos hn _ _ _).le) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity

end
end Typical.Survival

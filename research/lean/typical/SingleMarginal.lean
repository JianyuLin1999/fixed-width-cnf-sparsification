import SecondOrder

/-!
# Uniform exponential accuracy for the price of a single edge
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

theorem Precise.pin_exact (hp : Precise h j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (hy : Y.card ≤ h) :
    ((pinned H j Y).card:ℝ) ≤
      (1+8*Z⁻¹) * pinPrice n j Y.card * (layer j H).card := by
  have hZ : 0 < Z := by linarith
  have hu : 0 ≤ pinPrice n j Y.card := by exact div_nonneg (by positivity) (ideal_pos hn _ _ _).le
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
    exact mul_le_mul (le_refl _) hlo
      (mul_nonneg (by linarith) (ideal_pos hn _ _ _).le) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity


theorem Precise.sparse_lower (hp : Precise 2 j Z H) (hz : 256 ≤ Z)
    (hn : 0 < n) (he : (layer j H).Nonempty) (m : ℕ) :
    1 - (1+8*Z⁻¹)*(m * pinPrice n j 2) ≤ survivor H j m := by
  obtain ⟨F,hF,hc,hs⟩ := minimizer H j m
  rw [hs,le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr he))]
  have hsub : layer j H ⊆ avoids (layer j H) F ∪ F.biUnion (pinned H j) := by
    intro X hx
    by_cases hg : Free F X
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hg⟩)
    simp only [Free,not_forall,not_not] at hg
    obtain ⟨Y,hy,hy'⟩ := hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨Y,hy,mem_filter.mpr ⟨hx,hy'⟩⟩)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at hi
  have hp' : 0 ≤ pinPrice n j 2 := div_nonneg (by positivity) (ideal_pos hn _ _ _).le
  have hz' : 0 < Z := by linarith
  have hh (Y) (hy : Y ∈ F) :
      ((pinned H j Y).card:ℝ) ≤ (1+8*Z⁻¹) * pinPrice n j 2 * (layer j H).card := by
    have hw := uniform_layer H 2 _ (hF hy)
    simpa only [hw] using hp.pin_exact hz hn hw.le
  have ht := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at ht
  have hd := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  linarith only [hi,hd]

end
end Typical.Survival

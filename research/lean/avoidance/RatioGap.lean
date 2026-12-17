import RatioModel

/-!
# Comparing the optimal ratio to ordinary loss
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem decay (hu : 0 ≤ u) (ht : u ≤ t) (H : Graph V) (W X : Finset V) :
    Sprinkle.Z H W t X ≤ Sprinkle.Z H W u X := by
  have h := DualTime.pressure hu (sub_nonneg.mpr ht) H W X
  rw [add_sub_cancel] at h
  exact h.trans (mul_le_of_le_one_left (Z_nonneg hu _ _ _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (by linarith))))

theorem val_le (hu : 0 ≤ u) (ht : u ≤ t) (H : Graph V) (W X : Finset V) :
    value H W t u X ≤ 1 := by
  obtain ⟨K,_,he⟩ := attained H W X t u
  by_cases hx : Legal H X
  · have hh := att_legal (hu.trans ht) hu hx he
    rw [←he,ratio,div_le_one (Z_pos hu hh W)]
    exact decay hu ht _ _ _
  · rw [val_zero hx];norm_num

theorem loss_nn (hu : 0 ≤ u) (ht : u ≤ t) (H : Graph V) (W X : Finset V) :
    0 ≤ lossAt H W t u X :=
  neg_nonneg.mpr (Real.log_nonpos (val_nn (hu.trans ht) hu _ _ _) (val_le hu ht _ _ _))

theorem loss_lower (hu : 0 ≤ u) (ht : u ≤ t) (hx : Legal H X) (W : Finset V) :
    lossAt H W t u X ≤ Sprinkle.D H W t X := by
  have h₁ := Z_pos (hu.trans ht) hx W
  have h₂ := Z_pos hu hx W
  have hv := div_le_iff₀ h₂ |>.mp (from_original H W X t u)
  have hw := hv.trans (mul_le_of_le_one_right (val_nn (hu.trans ht) hu _ _ _) (Z_le hu _ _ _))
  exact neg_le_neg (Real.log_le_log h₁ hw)

theorem section_bound (hu : 0 ≤ u) (ht : 0 ≤ t) (ha : Allows H W X K) (hy : Y ⊆ W) :
    Sprinkle.Z K W t Y ≤ value H W t u (X ∪ Y) * Sprinkle.Z K W u ∅ := by
  by_cases hl : Legal K Y
  · exact ((div_le_iff₀ (Z_pos hu hl W)).mp (continue_le ha hy _ _)).trans
      (mul_le_mul_of_nonneg_left (Z_anti hu _ _ (empty_subset _)) (val_nn ht hu _ _ _))
  · rw [Z_zero hl]
    exact mul_nonneg (val_nn ht hu _ _ _) (Z_nonneg hu _ _ _)

end
end Flagship.Containers.Routing.RatioBound

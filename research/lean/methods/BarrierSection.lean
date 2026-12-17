import BarrierProduct

/-!
# The upper product inequality from successive restrictions
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem at_fiber (_ht : 0 ≤ t) (hu : 0 ≤ u) (hw : W ⊆ U) (hy : Y ⊆ U)
    (h : Allows (H ∪ G) U (X ∪ S) K) :
    Sprinkle.Z K W t Y ≤ value H W t u X * Sprinkle.Z K W u Y := by
  by_cases hY : Legal K Y
  · have ha : Allows H W X (residual K Y W) := by
      intro T hT hl E he he'
      have h₁ := h (Y ∪ T) (union_subset hy (hT.trans hw)) ((residual_legal hT).mp hl)
      exact h₁ _ (mem_union_left _ he) (he'.trans
        (union_subset_union subset_union_left subset_union_right))
    have hb := lower ha t u
    rw [ratio,residual_Z,residual_Z,div_le_iff₀ (Z_pos hu hY W)] at hb
    exact hb
  · rw [Z_zero hY,Z_zero hY,mul_zero]

theorem upper_product (hd : Disjoint W D) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (H G : Graph V) (X S : Finset V) :
    value (H ∪ G) (W ∪ D) t u (X ∪ S) ≤ value H W t u X * value G D t u S := by
  obtain ⟨K,h,hk⟩ := attained (H ∪ G) (W ∪ D) (X ∪ S) t u
  rw [←hk,ratio]
  by_cases he : Legal K ∅
  case neg =>
    rw [Z_zero he,zero_div];exact mul_nonneg (val_nn ht hu ..) (val_nn ht hu ..)
  rw [div_le_iff₀ (Z_pos hu he _),law_split hd,law_split hd]
  change law W t (Sprinkle.Z K D t) ≤ _ * law W u (Sprinkle.Z K D u)
  have ha : Allows (G ∪ H) (W ∪ D) (S ∪ X) K := by rwa [union_comm G,union_comm S]
  calc
    _ ≤ value G D t u S * law W t (Sprinkle.Z K D u) := by
      rw [←law_left]
      exact law_mono ht fun Y hy => at_fiber ht hu subset_union_right
        (hy.trans subset_union_left) ha
    _ ≤ value G D t u S * (value H W t u X * law W u (Sprinkle.Z K D u)) := by
      apply mul_le_mul_of_nonneg_left _ (val_nn ht hu ..)
      rw [swap,swap W D u,←law_left]
      exact law_mono hu fun Y hy => at_fiber ht hu subset_union_left
        (hy.trans subset_union_right) h
    _ = _ := by ring

end
end Flagship.Containers.Routing.RatioBound.Barrier

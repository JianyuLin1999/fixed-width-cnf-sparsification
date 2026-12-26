import FiberMarginal
import FiberObservation
import FiberPrices

/-!
# The cost of retaining a large fraction of the legal samples
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem cut_scalar (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z) (hy : y ≤ 1) :
    x*(-log z) ≤ y*(-log y)+y := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,zero_mul]
    have hy' := hx.trans hxy
    exact add_nonneg (mul_nonneg hy' (neg_nonneg.mpr (log_nonpos hy' hy))) hy'
  have hp := h.trans_le hxy
  have hv := log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne'] at hv
  have he := mul_le_mul_of_nonneg_right hv hx
  rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ h.ne',one_mul] at he
  have hf := mul_le_mul_of_nonneg_right (neg_le_neg (log_le_log h hxz)) hx
  have hg := mul_le_mul_of_nonneg_right hxy (neg_nonneg.mpr (log_nonpos hp.le hy))
  linarith only [he,hf,hg,h]

theorem cut_loss (hp : 0 < p) (hu : p < 1) (hb : Based H W)
    (hs : B ⊆ W) (hk : IdealOn B K) (ha : chance W p H ∅ * (1-η) ≤ hit W p H B K) :
    (1-η)*loss B K p ≤ clock p * deficit W p H B + 1 := by
  have hc := initial_pos hp hu hb
  apply le_of_mul_le_mul_left _ hc
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right ha (loss_nn hk hp hu)).trans ?_
  rw [hit_near hs,mul_add,mul_one,←Vertex.avg_mul]
  have he : ∀ Y, slice B p H K Y * loss B K p ≤
      chance B p H Y * (-log (chance B p H Y)) + chance B p H Y := by
    intro Y
    obtain ⟨h₁,h₂,h₃⟩ := slice_bounds hp hu B H K Y
    exact cut_scalar h₁ h₂ h₃ (chance_one hp hu _ _ _)
  refine (Vertex.avg_le (strict_ray hp).le (ray_lt hu).le (fun Y _ => he Y)).trans ?_
  rw [Vertex.avg_plus,joined hs]
  exact add_le_add_left (average_cost hs hp hu hb) _

end
end Flagship.Containers.Routing.Fibers

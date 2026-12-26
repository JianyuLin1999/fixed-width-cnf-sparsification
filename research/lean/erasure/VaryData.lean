import VaryResidual
import VaryProduct
import VaryTilt

/-!
# Thinning and relative entropy against a product reference
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem dual_thin (hf : Density W p f) (hb : 0 < β) (hb' : β ≤ 1/8)
    (l : Finset V → ℝ) :
    ex W p f (fun X => avg X β l) ≤
      ent W p f / 8 + log (avg W (p*β) (fun X => exp (l X))) := by
  have hu := dual_le hf (fun X => 8 * avg X β l)
  rw [ex_scale] at hu
  have he := log_le_log
    (avg_pos hf.pos hf.small (f:=fun X => exp (8*avg X β l)) (fun _ _ => exp_pos _))
    (product_eight hf.pos hf.small hb hb' W l)
  rw [log_exp] at he
  linarith

theorem ent_proj [DecidableEq V] (hf : Density W p f) (hb : 0 < β) (hb' : β ≤ 1/8) :
    ent W (p*β) (proj W p β f) ≤ ent W p f / 8 := by
  have hu : β < 1 := by linarith
  refine dual_bound (hf.proj hb hu) (fun l => ?_)
  rw [proj_ex hf hu]
  exact dual_thin hf hb hb' _

theorem avg_positive_at (hp : 0 < p) (hp' : p < 1) (hf : ∀ X ⊆ W, 0 ≤ f X)
    (hx : X ⊆ W) (hpX : 0 < f X) : 0 < avg W p f := by
  have hh := avg_strict hp hp' (f:=fun _ => 0) (g:=f) hf hx hpX
  rwa [avg_const] at hh

theorem avg_witness (hp : 0 < p) (hp' : p < 1) (hh : 0 < avg W p f) :
    ∃ X, X ⊆ W ∧ 0 < f X := by
  by_contra! hx
  exact (not_le.mpr hh) (avg_mono hp.le hp'.le hx)

variable [DecidableEq V]

theorem proj_above (hf : Density W p f) (hb : β < 1)
    (hX : X ⊆ W) (hY : Y ⊆ X) (hu : 0 < f X) :
    0 < proj W p β f Y := by
  have ht := mul_rate hf.pos hb
  refine avg_positive_at (rem_pos ht hf.small) (rem_lt ht hf.small)
    (fun Z hz => hf.nn _ (union_subset (hY.trans hX) hz)) hX ?_
  rwa [union_eq_right.mpr hY]

theorem proj_below (hf : Density W p f) (hb : β < 1) (hY : Y ⊆ W)
    (hu : 0 < proj W p β f Y) :
    ∃ X, X ⊆ W ∧ Y ⊆ X ∧ 0 < f X := by
  have ht := mul_rate hf.pos hb
  obtain ⟨Z,hz,h⟩ := avg_witness (rem_pos ht hf.small) (rem_lt ht hf.small) hu
  exact ⟨Y ∪ Z,union_subset hY hz,subset_union_left,h⟩

end
end Flagship.Containers.Routing.Erasure

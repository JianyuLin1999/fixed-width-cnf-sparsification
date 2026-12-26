import RepairBoundary
import RepairRows

/-!
# The step that isolates a vertex of small residual degree
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem light_number (hl : 2 ≤ L) (hy : 0 ≤ y) (hi : y ≤ x) (hd : y ≤ 1/4) :
    2*y + boundaryCost L*(2*y-x) ≤ stepCost L*(x*|1-x|) := by
  have hx := hy.trans hi
  have hc := boundary_pos hl
  obtain ⟨hs,hh⟩ := step_large hl
  rcases le_total (3/4) x with h|h
  · have hu : 2*y-x ≤ -y := by linarith
    have ha : 2*y + boundaryCost L*(2*y-x) ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ boundaryCost L by linarith),
        mul_le_mul_of_nonneg_right hc hy]
    exact ha.trans (mul_nonneg (by linarith) (mul_nonneg hx (abs_nonneg _)))
  have ht : 1/4 ≤ |1-x| := by linarith [le_abs_self (1-x)]
  have hv : x/4 ≤ x*|1-x| := by linarith only [mul_le_mul_of_nonneg_left ht hx]
  have hm : boundaryCost L*(2*y-x) ≤ boundaryCost L*(2*x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith only [hm,hi,mul_le_mul_of_nonneg_right hh (show 0 ≤ x/4 by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ stepCost L by linarith)]

theorem point_free (hf : Free H U) (hi : i ∈ U) (w : V → ℝ) :
    links H w {i} {i} = 0 := by
  have hh := hf i hi
  simp [links_point,deg,adj,sum_filter,hh]

theorem light_step (hw : ∀ i, 0 < w i) (hl : 2 ≤ L) (hf : Free H W) (hu : U ⊆ W)
    (hi : i ∈ U) (hd : deg H U w i ≤ 1/4) :
    pending H W w L U - pending H W w L (U \ {i}) ≤
      stepCost L*(bias H W w U - bias H W w (U \ {i})) := by
  have hs : ({i} : Finset V) ⊆ U := singleton_subset_iff.mpr hi
  have he := (Layout.clear _ ((hf.sub hu).sub hs) (w:=w)).bound hw
  rw [point_free (hf.sub hu) hi] at he
  have h₁ := rho_join hw H hs
  have h₂ := links_sub_right hs H w {i}
  rw [point_free (hf.sub hu) hi,links_point H w U] at h₂
  have ht := degree_split hu H w i
  have h₃ := light_number hl (degree_nn hw H U i)
    (show deg H U w i ≤ deg H W w i by linarith only [ht,degree_nn hw H (W \ U) i]) hd
  have hb : bias H W w U - bias H W w (U \ {i}) = w i * deg H W w i * |1-deg H W w i| := by
    unfold bias
    rw [←sum_sdiff hs,sum_singleton,add_sub_cancel_left]
  rw [pending_change H w hu hs,links_point H w (W \ U),hb]
  have hh : links H w {i} (U \ {i}) = w i * deg H U w i := by linarith only [h₂]
  rw [hh] at h₁ ⊢
  rw [ht] at h₃ ⊢
  linarith only [he,h₁,mul_le_mul_of_nonneg_left h₃ (hw i).le]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

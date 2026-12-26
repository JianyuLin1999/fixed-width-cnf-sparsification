import RepairSeparate
import RepairEstimate

/-!
# Forcing the erased vertices to be absent
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem erase_legal (H : Graph V) (h : Legal (singles A ∪ induced H B) Y) :
    Legal (induced H (A ∪ B)) Y := by
  intro E he hs
  obtain ⟨he,hu⟩ := mem_filter.mp he
  have ht : E ⊆ B := by
    intro i hi
    apply (mem_union.mp (hu hi)).resolve_left
    intro ha
    exact h _ (mem_union_left _ (mem_image_of_mem (fun x => ({x} : Finset V)) ha))
      (singleton_subset_iff.mpr (hs hi))
  exact h E (mem_union_right _ (mem_filter.mpr ⟨he,ht⟩)) hs

theorem erase_law (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (hr : ranked H X 2)
    (hd : Disjoint A B) :
    exp (-(t*vol w A))*survive (induced H B) B w t ≤
      survive (induced H (A ∪ B)) (A ∪ B) w t := by
  rw [vol,←all_single,←disjoint_law (sites_rank A).base (induced_rank hr B).base hd]
  apply Profile.monotone ht (fun i _ => (hw i).le)
  intro Y _
  by_cases hh : Legal (singles A ∪ induced H B) Y
  · simp [okay,hh,erase_legal H hh]
  simpa [okay,hh] using ok_nn (induced H (A ∪ B)) Y

theorem estimate_erase (hw : ∀ i, 0 < w i) (ht : 0 < t) (hr : ranked H X 2)
    (hd : Disjoint A B) (hh : Estimate (induced H B) B w t b) :
    Estimate (induced H (A ∪ B)) (A ∪ B) w t (vol w A+b) := by
  obtain ⟨T,hp,he⟩ := hh
  have hs : induced H B ⊆ induced H (A ∪ B) := by
    intro E hh
    exact mem_filter.mpr ⟨(mem_filter.mp hh).1,Subset.trans (mem_filter.mp hh).2 subset_union_right⟩
  refine ⟨T,costly_mono hs hp,?_⟩
  have hh := (Profile.safe (induced_rank hr B).base ht.le (fun i _ => hw i)).1
  have hl := log_le_log (mul_pos (exp_pos _) hh) (erase_law hw ht.le hr hd)
  rw [log_mul (exp_pos _).ne' hh.ne',log_exp] at hl
  have h : t ≤ upperRate t := by unfold upperRate; nlinarith
  unfold Dloss at he ⊢
  linarith only [he,hl,mul_le_mul_of_nonneg_right h (vol_nn hw A)]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

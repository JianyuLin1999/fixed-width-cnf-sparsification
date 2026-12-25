import JumpExample
import SpectrumExtra

/-!
# Costs and separation of the example covers
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
theorem model_leaf (T : ℝ) (i : Fin (m+2)) :
    (∑ v ∈ leaf i, modelWeight m T v) =
      if i = (0:Fin (m+1)).succ then T+gapAt m T else T := by
  induction i using Fin.cases with
  | zero =>
    simp only [leaf,Fin.cases_zero]
    rw [sum_image (show Injective (Prod.mk (α:=Bool) (β:=Fin (m+1)) false) from
      fun _ _ h => by simpa using h).injOn]
    simpa using model_total m T
  | succ j =>
    simp only [Fin.succ_inj]
    simp [leaf,modelWeight]
    split <;> ring

theorem model_distance (h : Zone m δ) (hm : 2 ≤ m) (hl : theta m-δ ≤ T) (hu : T ≤ theta m)
    (i j : Fin (m+2)) (hne : i ≠ j) :
    1/4 ≤ ∑ v ∈ leaf i \ leaf j, modelWeight m T v := by
  have hw (v) : 0 ≤ modelWeight m T v := (model_pos h hm hl hu v).le
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact (hne rfl).elim
    | succ k =>
      have he : leaf (0:Fin (m+2)) \ leaf k.succ =
          (leaf (0:Fin (m+2))).erase (false,k) := by
        ext ⟨b,l⟩
        cases b <;> simp [leaf]
      have ha : (false,k) ∈ leaf (0:Fin (m+2)) := by simp [leaf]
      have hb := sum_erase_add _ (modelWeight m T) ha
      rw [model_leaf,if_neg (Ne.symm (Fin.succ_ne_zero _))] at hb
      rw [he]
      linarith only [hb,(model_bounds h hm hl hu k).2,h.interior hm,hl]
  | succ k =>
    have he : (true,k) ∈ leaf k.succ \ leaf j :=
      mem_sdiff.mpr ⟨(leaf_mark _ _).mpr rfl,fun hj => hne ((leaf_mark _ _).mp hj).symm⟩
    exact (show (1:ℝ)/4 ≤ modelWeight m T (true,k) from by
      simp [modelWeight]; norm_num).trans (single_le_sum (fun v _ => hw v) he)

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset

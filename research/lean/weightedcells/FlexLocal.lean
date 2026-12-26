import FlexIntervals

/-!
# Optimization over all restrictions with no cardinality assumption
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def localBound (w β : V → ℝ) (t : ℝ) (H : Graph V) (S W A : Finset V) :=
  pay w β t S + log (part w t H S A) + (base w β t W - base w β t A)

theorem minimum (H : Graph V) (S W : Finset V) (w β : V → ℝ) (t : ℝ) :
    ∃ A ⊆ W, ∀ B ⊆ W, localBound w β t H S W A ≤ localBound w β t H S W B := by
  obtain ⟨A,ha,hu⟩ := exists_min_image W.powerset (localBound w β t H S W)
    (powerset_nonempty W)
  exact ⟨A,mem_powerset.mp ha,fun B hb => hu B (mem_powerset.mpr hb)⟩

theorem offset (hv : v ∈ A) (hu : v ∈ W) (w β : V → ℝ) (t : ℝ) :
    base w β t (W.erase v) - base w β t (A.erase v) =
      base w β t W - base w β t A := by
  unfold base
  have hl := add_sum_erase _ (fun i => (1-β i)*(t*w i)) hv
  have hr := add_sum_erase _ (fun i => (1-β i)*(t*w i)) hu
  linarith only [hl,hr]

theorem build (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) (hb : ∀ i, β i < 1)
    (hd : Disjoint S W) (D : Finset V) (hD : D ⊆ W) :
    Admits H w β t S W (localBound w β t H S W D) := by
  induction W using Finset.strongInductionOn generalizing S D with
  | _ W ih =>
    by_cases hs : Legal H S
    case neg => exact ⟨id,id,fun I hi hi' => False.elim (hs (hi.mono hi'))⟩
    obtain ⟨A,ha,hm⟩ := minimum H S W w β t
    refine Admits.weaken (L:=localBound w β t H S W A) ?_ (fun _ => hm D hD)
    rcases le_or_gt (base w β t A) (log (part w t H S A)) with hl|hl
    · have hu : (S ∪ W) \ S = W := by
        ext v
        simp only [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.resolve_left h.2,
          fun h => ⟨Or.inr h,disjoint_right.mp hd h⟩⟩
      refine ⟨fun _ => S,fun _ => S ∪ W,fun I _ h₁ h₂ =>
        ⟨Subset.rfl,h₁,h₂,Subset.rfl,fun _ _ _ _ => rfl,?_,?_⟩⟩
      · rw [hu,localBound]
        linarith
      · rw [hu]
        intro B hB
        have h := hm B hB
        unfold localBound at h
        linarith
    obtain ⟨v,hv,hy⟩ := pivot hw ht hs hl
    have hu := ha hv
    have he := Disjoint.mono_right (erase_subset v W) hd
    have hvs : v ∉ S := disjoint_right.mp hd hu
    have ha' : A.erase v ⊆ W.erase v := erase_subset_erase v ha
    refine split hu hd
      ((ih _ (erase_ssubset hu) (disjoint_insert_left.mpr ⟨notMem_erase _ _,he⟩) _ ha').weaken ?_)
      ((ih _ (erase_ssubset hu) he _ ha').weaken ?_)
    · intro hi
      unfold localBound
      rw [offset hv hu]
      exact add_le_add_left (branch_yes hw ht hb hs hi hvs hy) _
    · intro _
      unfold localBound
      rw [offset hv hu]
      exact add_le_add_left (add_le_add_right
        (log_le_log (part_pos hw ht hs _) (part_erase hw ht hv H S)) _) _

end
end Flagship.Containers.Routing.WeightedCells

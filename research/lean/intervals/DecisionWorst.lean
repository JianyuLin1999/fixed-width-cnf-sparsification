import DecisionIntervals

/-!
# Selecting the worst induced restriction at every node
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

theorem build (ht : 0 < t) (hb : β < 1) (hd : Disjoint S W) (D : Finset V) (hD : D ⊆ W) :
    Admits H t β S W (localBudget t β H S W D) := by
  induction W using Finset.strongInductionOn generalizing S D with
  | _ W ih =>
    by_cases hs : Legal H S
    case neg => exact ⟨id,id,fun I hi hi' => False.elim (hs (hi.mono hi'))⟩
    obtain ⟨A,ha,hm⟩ := minimum H S W t β
    refine Admits.weaken (b := localBudget t β H S W A) ?_ (fun _ => hm D hD)
    rcases le_or_gt (base t β * A.card) (Real.log (sectionMass t H S A)) with hl|hl
    · have hu : (S ∪ W) \ S = W := by
        ext v
        simp only [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.resolve_left h.2,
          fun h => ⟨Or.inr h,disjoint_right.mp hd h⟩⟩
      refine ⟨fun _ => S,fun _ => S ∪ W,fun I _ h₁ h₂ =>
        ⟨Subset.rfl,h₁,h₂,Subset.rfl,fun _ _ _ _ => rfl,?_,?_⟩⟩
      · unfold charge localBudget budget
        rw [hu, min_eq_left hl]
        exact le_of_eq (by ring)
      · rw [hu]
        intro B hB
        have h := hm B hB
        unfold localBudget budget at h
        rw [min_eq_left hl] at h
        linarith only [h,min_le_right (base t β * B.card) (Real.log (sectionMass t H S B))]
    obtain ⟨v,hv,hy⟩ := normalized_drop ht hs hl
    have hw := ha hv
    have he := Disjoint.mono_right (erase_subset v W) hd
    have hvs : v ∉ S := disjoint_right.mp hd hw
    have hu : A.erase v ⊆ W.erase v := erase_subset_erase v ha
    refine split hw hd
      ((ih _ (erase_ssubset hw) (disjoint_insert_left.mpr ⟨notMem_erase _ _,he⟩) _ hu).weaken ?_)
      ((ih _ (erase_ssubset hw) he _ hu).weaken ?_)
    · intro hi
      unfold localBudget
      rw [offset hv hw]
      exact add_le_add_left (yes_le ht hb hs hvs hi hl hy) _
    · intro _
      unfold localBudget
      rw [offset hv hw]
      exact add_le_add_left (no_le ht hs hl v) _

end Decision
end
end Flagship.Containers.Routing

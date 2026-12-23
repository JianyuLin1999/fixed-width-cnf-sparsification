import DecisionCells
import RobustOptimum

/-!
# Local covers avoid all forced vertices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

def Hereditary (H : Graph V) (q δ : ℝ) (T C : Finset V) : Prop :=
  ∀ A ⊆ C, ∃ G, Covers G (induced H A) ∧ Based G (A \ T) ∧ bill q G ≤ δ*q*(A \ T).card

theorem hereditary (hq : 0 ≤ q) (hs : Legal H T) (hr : ∀ E ∈ H, E.card ≤ r)
    (h : ∀ B ⊆ C \ T, Costs q δ (residual H T B) B) :
    Hereditary H q δ T C := by
  intro A ha
  obtain ⟨G,hg,hu⟩ := h (A \ T) (sdiff_subset_sdiff ha Subset.rfl)
  have hl := lift_cover hg
  have hb : Based G (A \ T) := on_cover
    (ranked.base (r:=r) (residual_ok hs hr)) hg
  let J := G.filter fun F => ∃ E ∈ induced H A, F ⊆ E
  refine ⟨J,⟨?_,?_⟩,fun F hf => hb F (mem_filter.mp hf).1,le_trans ?_ hu⟩
  · intro E he
    obtain ⟨hm,hA⟩ := mem_filter.mp he
    have ht : E ⊆ T ∪ (A \ T) := cut.mp (sdiff_subset_sdiff hA Subset.rfl)
    obtain ⟨F,hf,hF⟩ := hl.1 _ (mem_filter.mpr ⟨hm,ht⟩)
    exact ⟨F,mem_filter.mpr ⟨hf,E,he,hF⟩,hF⟩
  · intro F hf
    obtain ⟨hm,hF⟩ := mem_filter.mp hf
    exact ⟨(hb F hm).1,hF⟩
  · change bill q J ≤ bill q G
    rw [bill_sum,bill_sum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

theorem ordinary (hd : 0 ≤ δ) (hq : 0 ≤ q) (h : Hereditary H q δ T C) :
    Costs q δ (induced H C) C := by
  obtain ⟨G,hg,_,hp⟩ := h C Subset.rfl
  have hu : (C \ T).card ≤ C.card := card_le_card sdiff_subset
  exact ⟨G,hg,hp.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hu) (mul_nonneg hd hq))⟩

end Decision
end
end Flagship.Containers.Routing

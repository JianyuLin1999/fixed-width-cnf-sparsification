import PolarPrice

/-!
# The legal deletion criterion survives every legal restriction and contraction
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem split_constant (hx : Legal H X) (he : E ∈ H)
    (h : ¬Legal H (insert v X) ∨ Legal H (X ∪ E.erase v)) : v ∉ X := by
  intro hm
  rcases h with h|h
  · rw [insert_eq_of_mem hm] at h
    exact h hx
  · apply h E he
    intro w hw
    by_cases h' : w = v
    · exact mem_union_left _ (h' ▸ hm)
    · exact mem_union_right _ (mem_erase.mpr ⟨h',hw⟩)

theorem residual_whole (H : Graph V) (S W X : Finset V) :
    Legal (residual H S W) X ↔ Legal H (S ∪ (X ∩ W)) := by
  rw [← residual_legal (inter_subset_right (s₁:=X))]
  constructor
  · exact fun h E he hs => h E he (hs.trans inter_subset_left)
  intro h F hf hs
  apply h F hf
  refine subset_inter hs ?_
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  intro v hv
  obtain ⟨hv,hm⟩ := mem_sdiff.mp hv
  exact (mem_union.mp ((mem_filter.mp he).2 hv)).resolve_left hm

theorem Exposed.branch (hh : Exposed H) (S W : Finset V) :
    Exposed (residual H S W) := by
  intro X hx F hf
  rw [residual_whole] at hx
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨he,hw⟩ := mem_filter.mp he
  obtain ⟨v,hv,h⟩ := hh _ hx E he
  have hn := split_constant hx he h
  have hs : v ∉ S := fun h => hn (mem_union_left _ h)
  have hm := (mem_union.mp (hw hv)).resolve_left hs
  refine ⟨v,mem_sdiff.mpr ⟨hv,hs⟩,?_⟩
  simp only [residual_whole]
  rcases h with h|h
  · left
    have eq : S ∪ (insert v X ∩ W) = insert v (S ∪ (X ∩ W)) := by
      ext w
      by_cases e : w = v
      · simp [e,hm]
      · simp [e]
    rwa [eq]
  · right
    apply legal_down H E _ h
    intro w hw
    simp only [mem_union,mem_inter,mem_sdiff,mem_erase] at hw ⊢
    tauto

end Shadow

end
end Flagship.Containers.Routing

import PolarSection

/-!
# Nested large intersections suffice, even with unrestricted vertex degrees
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

/-- On each edge the intersections with at least two points are nested.
There is no restriction on the number of different singleton intersections. -/
def ChainOnEdges (H : Graph V) : Prop :=
  ∀ E ∈ H, ∀ F ∈ H, ∀ G ∈ H,
    1 < (E ∩ F).card → 1 < (E ∩ G).card →
      (E ∩ F ⊆ E ∩ G ∨ E ∩ G ⊆ E ∩ F)

def LinearEdges (H : Graph V) : Prop :=
  ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).card ≤ 1

theorem LinearEdges.chain (hl : LinearEdges H) : ChainOnEdges H := by
  intro E he F hf G hg h _
  have eq : E = F := by
    by_contra hn
    exact h.not_ge (hl E he F hf hn)
  subst F
  right
  simp

theorem large_trace (hx : Legal H X) (ha : ∀ v ∈ E, Legal H (insert v X))
    (hf : F ∈ H) (hs : F ⊆ X ∪ E) :
    1 < (E ∩ F).card := by
  have hh : ¬ F ⊆ X := hx F hf
  obtain ⟨v,hv,hn⟩ := not_subset.mp hh
  have he := (mem_union.mp (hs hv)).resolve_left hn
  by_contra! h
  apply ha v he F hf
  intro w hw
  rcases mem_union.mp (hs hw) with h'|h'
  · exact mem_insert_of_mem h'
  · exact mem_insert.mpr (Or.inl ((card_le_one_iff.mp h) (mem_inter.mpr ⟨h',hw⟩)
      (mem_inter.mpr ⟨he,hv⟩)))

theorem ChainOnEdges.exposed (hn : ChainOnEdges H) : Exposed H := by
  intro X hx E he
  by_cases ha : ∀ v ∈ E, Legal H (insert v X)
  · let U := induced H (X ∪ E)
    have ne : U.Nonempty := ⟨E,mem_filter.mpr ⟨he,subset_union_right⟩⟩
    obtain ⟨F,hf,hmin⟩ := exists_min_image U (fun T => (E ∩ T).card) ne
    obtain ⟨hm,hs⟩ := mem_filter.mp hf
    obtain ⟨v,hv,hxv⟩ := not_subset.mp (hx F hm)
    have hve := (mem_union.mp (hs hv)).resolve_left hxv
    refine ⟨v,hve,Or.inr ?_⟩
    intro G hg hg'
    have hgs := hg'.trans (union_subset_union Subset.rfl (erase_subset _ _))
    have hi : G ∈ U := mem_filter.mpr ⟨hg,hgs⟩
    have hfg : E ∩ F ⊆ E ∩ G := by
      rcases hn E he F hm G hg (large_trace hx ha hm hs) (large_trace hx ha hg hgs) with h|h
      · exact h
      · exact (eq_of_subset_of_card_le h (hmin G hi)).symm.subset
    exact (mem_erase.mp ((mem_union.mp (hg' (mem_inter.mp
      (hfg (mem_inter.mpr ⟨hve,hv⟩))).2)).resolve_left hxv)).1 rfl
  · push Not at ha
    obtain ⟨v,hv,h⟩ := ha
    exact ⟨v,hv,Or.inl h⟩

end Shadow

end
end Flagship.Containers.Routing

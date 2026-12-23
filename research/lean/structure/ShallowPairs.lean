import ShallowLayers
import SpanningMoment

/-!
# Pairs witnessed by short traces
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


/-- A hereditary bound on two-point traces within any one edge. -/
def LinearPairs (H : Graph V) (d : ℕ) :=
  ∀ E ∈ H, ∀ C ⊆ E, (layer H C 2).card ≤ d*C.card

def pairs (H : Graph V) (C : Finset V) (k : ℕ) :=
  (C.powersetCard 2).filter fun F => ∃ T ∈ view H C, T.card ≤ k+1 ∧ F ⊆ T

theorem mem_pairs :
    F ∈ pairs H C k ↔ F.card = 2 ∧ ∃ T ∈ view H C, T.card ≤ k+1 ∧ F ⊆ T := by
  rw [pairs,mem_filter,mem_powersetCard]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
  obtain ⟨T,ht,_,hs⟩ := h.2
  exact hs.trans (inside ht)

theorem isolated (ht : T ∈ view H C) (hf : F ⊆ T) (h₂ : F.card = 2)
    (hs : X ⊆ C) (hu : F ⊆ X) (hx : ∀ v ∈ T \ F, v ∉ X) :
    F ∈ layer H X 2 := by
  obtain ⟨_,E,he,rfl⟩ := mem_view.mp ht
  refine mem_filter.mpr ⟨mem_view.mpr ⟨card_pos.mp (by omega),E,he,?_⟩,h₂⟩
  ext v
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    exact by_contra fun hm => hx v (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ha,hs hb⟩,hm⟩) hb
  · intro h
    exact mem_inter.mpr ⟨(mem_inter.mp (hf h)).1,hu h⟩

theorem include_pair (ht : T ∈ view H C) (hf : F ⊆ T) (h₂ : F.card = 2)
    (hs : X ⊆ C) :
    mark (F ⊆ X) ≤ mark (F ∈ layer H X 2) + ∑ v ∈ T \ F, mark (insert v F ⊆ X) := by
  have hn (v) (_ : v ∈ T \ F) := mark_nonneg (insert v F ⊆ X)
  by_cases hu : F ⊆ X
  · rw [mark_true hu]
    by_cases hx : ∀ v ∈ T \ F, v ∉ X
    · rw [mark_true (isolated ht hf h₂ hs hu hx)]
      exact le_add_of_nonneg_right (sum_nonneg hn)
    push Not at hx
    obtain ⟨v,hv,h⟩ := hx
    exact le_add_of_nonneg_of_le (mark_nonneg _)
      ((mark_true (insert_subset_iff.mpr ⟨h,hu⟩)).symm.le.trans (single_le_sum hn hv))
  rw [mark_false hu]
  exact add_nonneg (mark_nonneg _) (sum_nonneg hn)

end
end Flagship.Containers.Routing.Traces

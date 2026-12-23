import KeepMatroid
import MinEdges

/-!
# Uniqueness of the circuit through a pivotal element
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem contains_edge (hx : ¬Legal H X) : ∃ E ∈ trim H, E ⊆ X := by
  unfold Legal at hx
  push Not at hx
  obtain ⟨F,hf,hs⟩ := hx
  obtain ⟨E,he,ht⟩ := trim_cover H _ hf
  exact ⟨E,he,ht.trans hs⟩

theorem unique_iff (hc : (core H Z).Nonempty) :
    ¬Legal H (core H Z) ↔ ∃! E, E ∈ trim H ∧ E ⊆ Z := by
  constructor
  · intro hl
    obtain ⟨E,he,hs⟩ := contains_edge hl
    refine ⟨E,⟨he,hs.trans (core_sub ..)⟩,?_⟩
    rintro F ⟨hf,ht⟩
    exact (trim_antichain H _ hf _ he fun _ hv =>
      (mem_filter.mp (hs hv)).2.2 _ (trim_subset H hf) ht).symm
  rintro ⟨E,⟨he,hs⟩,hu⟩ hl
  obtain ⟨u,hv⟩ := hc
  refine hl _ (trim_subset H he) fun v hv' => mem_filter.mpr
    ⟨hs hv',(mem_filter.mp hv).2.1,fun F hf ht => ?_⟩
  obtain ⟨G,hg,hw⟩ := trim_cover H F hf
  exact hw ((hu G ⟨hg,hw.trans ht⟩).symm ▸ hv')

theorem unique (hb : Based H W) :
    matroidal H W ↔ ∀ Z ⊆ W, (core H Z).Nonempty → ∃! E, E ∈ trim H ∧ E ⊆ Z := by
  rw [matroid_iff hb]
  exact ⟨fun hr Z hz hc => (unique_iff hc).mp fun hl => hr Z hz ⟨hc,hl⟩,
    fun h Z hz hh => (unique_iff hh.1).mpr (h Z hz hh.1) hh.2⟩

theorem matroid_no_fork (hb : Based H W) : matroidal H W ↔ ¬fork H W := by
  rw [matroid_iff hb,fork_iff,not_not]

end
end Flagship.Containers.Routing.Persistence

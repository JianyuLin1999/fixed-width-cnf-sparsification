import SeventeenCubeFace

/-!
# Halfspaces disjoint from a pattern inside the cube
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
noncomputable section
universe v
variable {I : Type v} {Q S : Finset I} {D E : Finset (Finset I)}

/-- Every collection of halves missing a nonempty pattern is consistent.
Each such half fixes one coordinate of that pattern. -/
theorem CubeSix.avoid (c : CubeSix Q D) (he : E ⊆ D)
    (hs : S ⊆ Q) (hn : S.Nonempty) (hd : ∀ A ∈ E, Disjoint A S) :
    E.card ≤ 3 ∧ S.card ≤ 2^(3 - E.card) := by
  have ht (A) (ha : A ∈ E) : Q \ A ∉ E := by
    intro h
    obtain ⟨i,hi⟩ := hn
    exact disjoint_left.mp (hd _ h)
      (mem_sdiff.mpr ⟨hs hi,fun hh => disjoint_left.mp (hd A ha) hh hi⟩) hi
  obtain ⟨h,h'⟩ := c.face he ht
  refine ⟨h,(card_le_card ?_).trans_eq h'⟩
  exact fun i hi => mem_filter.mpr ⟨hs hi,fun A ha hh => disjoint_left.mp (hd A ha) hh hi⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

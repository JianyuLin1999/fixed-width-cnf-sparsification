import PivotalSlope
import RoundProductMean

/-!
# Survival under deletions inside a legal set
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem survives (hy : Legal H Y) (hf : F ∈ live H Y) (hr : R ⊆ Y) :
    F ∈ live H (Y \ R) ↔ ¬Legal H ((Y ∪ F) \ R) := by
  obtain ⟨hd,hn,hs⟩ := enter hy hf
  have he : (Y ∪ F) \ R = (Y \ R) ∪ F := by
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.mono_left hr).symm]
  rw [he]
  constructor
  · intro h hl
    obtain ⟨E,hE,hF⟩ := (lives h).1
    exact hl _ hE (cut.mp hF.subset)
  intro hl
  apply (leave (Z:=(Y \ R) ∪ F) hn ?_).2.2 |> fun hh =>
    (union_sdiff_cancel_right (hd.mono_left (show Y \ R ⊆ Y from sdiff_subset))) ▸ hh
  intro v hv
  exact mem_filter.mpr ⟨mem_union_right _ hv,hl,fun E hE h =>
    (mem_filter.mp (hs hv)).2.2 E hE (h.trans
      (union_subset (sdiff_subset.trans subset_union_left) subset_union_right))⟩

theorem disjoint_core (hz : ¬Legal H (Z \ R)) : Disjoint R (core H Z) := by
  unfold Legal at hz
  push Not at hz
  obtain ⟨E,he,hs⟩ := hz
  exact disjoint_left.mpr fun _ hv hw =>
    (mem_sdiff.mp (hs ((mem_filter.mp hw).2.2 E he (hs.trans sdiff_subset)))).2 hv

theorem core_sub (H : Graph V) (Z : Finset V) : core H Z ⊆ Z :=
  filter_subset _ _

theorem pivotal (hv : v ∈ Z) (hz : ¬Legal H Z) :
    v ∈ core H Z ↔ Legal H (Z.erase v) := by
  refine ⟨fun h E he hs => (mem_erase.mp (hs ((mem_filter.mp h).2.2 E he
    (hs.trans (erase_subset ..))))).1 rfl,fun h => mem_filter.mpr ⟨hv,hz,?_⟩⟩
  intro E he hs
  by_contra hn
  exact h _ he (fun w hw => mem_erase.mpr ⟨by rintro rfl; exact hn hw,hs hw⟩)

end
end Flagship.Containers.Routing.Persistence

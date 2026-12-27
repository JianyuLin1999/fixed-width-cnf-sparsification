import OmitAnchorLinks

/-!
# An exact optimality test at one fixed vertex cover

Fix the vertices A of the cover C that will not be purchased. The
complement of C is independent. At each vertex outside C we can
therefore choose separately between a singleton and the edges to A.
Only the subsets of C have to be tested.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {W A C D P : Finset V} {H : Graph V} {w : V → ℝ}

theorem anchor_min (hw : ∀ v, 0 < w v) (H : Graph V) (A : Finset V) (hp : P ⊆ D) :
    (∑ u ∈ D, w u * min 1 (deg H A w u)) ≤ mass w D - mass w P + links H w P A := by
  have h : mass w D - mass w P = mass w (D \ P) := (sum_sdiff_eq_sub hp).symm
  rw [h,←sum_sdiff hp]
  refine add_le_add (sum_le_sum fun u _ => ?_) (sum_le_sum fun u _ => ?_)
  · exact mul_le_of_le_one_right (hw u).le (min_le_left _ _)
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hw u).le

theorem anchor_iff (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (hs : C ⊆ W) (ho : Hits (singles C) H) :
    Costly H w (mass w C) ↔
      ∀ A ⊆ C, 2 * mass w A ≤ links H w A A +
        2 * ∑ u ∈ W \ C, w u * min 1 (deg H A w u) := by
  rw [anchor_links_iff hw hr hf hs]
  constructor
  · intro h A ha
    let P := (W \ C).filter fun u => deg H A w u ≤ 1
    have hp : P ⊆ W \ C := filter_subset _ _
    have hu : P ∪ A ⊆ W := union_subset (hp.trans sdiff_subset) (ha.trans hs)
    rw [cross_charge H w A (W \ C)]
    exact (anchor_split ho ha hp).mp (h _ hu)
  intro h S hS
  have hp : S \ C ⊆ W \ C := sdiff_subset_sdiff_left _ hS
  have ha : S ∩ C ⊆ C := inter_subset_right
  have he := (anchor_split (w:=w) ho ha hp).mpr
    ((h _ ha).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (anchor_min hw H (S ∩ C) hp) (by norm_num))))
  rwa [sdiff_union_inter] at he

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

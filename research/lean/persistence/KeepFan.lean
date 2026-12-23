import KeepLeaves

/-!
# Sets of simultaneously blocked insertions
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

def fan (H : Graph V) (W Y R : Finset V) :=
  R ⊆ blocked H W Y ∧ 2 ≤ R.card

def pivots (H : Graph V) (Y R : Finset V) :=
  Y.filter fun u => Legal H ((Y ∪ R).erase u)

theorem avoid (hy : Legal H Y) (hf : fan H W Y R) : Disjoint Y R := by
  refine disjoint_left.mpr fun v hv hw => ?_
  exact (mem_filter.mp (hf.1 hw)).2 (by rwa [insert_eq_of_mem hv])

theorem inside (hf : fan H W Y R) : R ⊆ W :=
  hf.1.trans (filter_subset ..)

theorem illegal (hf : fan H W Y R) : ¬Legal H (Y ∪ R) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < R.card from lt_of_lt_of_le (by decide) hf.2)
  exact fun h => (mem_filter.mp (hf.1 hv)).2 (legal_sub h
    (insert_subset (mem_union_right _ hv) subset_union_left))

theorem not_core (hy : Legal H Y) (hf : fan H W Y R) :
    R ⊆ spare H (Y ∪ R) := by
  intro v hv
  have hs : v ∈ Y ∪ R := mem_union_right _ hv
  refine mem_sdiff.mpr ⟨hs,fun h => ?_⟩
  obtain ⟨u,hu,hn⟩ := exists_mem_ne (show 1 < R.card from hf.2) v
  apply (mem_filter.mp (hf.1 hu)).2
  apply legal_sub ((pivotal hs (illegal hf)).mp h)
  exact insert_subset (mem_erase.mpr ⟨hn,mem_union_right _ hu⟩)
    fun _ hw => mem_erase.mpr ⟨by rintro rfl; exact disjoint_left.mp (avoid hy hf) hw hv,
      mem_union_left _ hw⟩

theorem pivot_set (hy : Legal H Y) (hf : fan H W Y R) :
    pivots H Y R = core H (Y ∪ R) := by
  ext v
  exact mem_filter.trans ⟨fun h => (pivotal (mem_union_left _ h.1) (illegal hf)).mpr h.2,
    fun h => ⟨(mem_union.mp (core_sub _ _ h)).resolve_right fun hv =>
      (mem_sdiff.mp (not_core hy hf hv)).2 h,
      (pivotal (core_sub _ _ h) (illegal hf)).mp h⟩⟩

end
end Flagship.Containers.Routing.Persistence

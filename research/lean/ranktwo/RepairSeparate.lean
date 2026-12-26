import RepairDifference
import RepairInduced

/-!
# Splitting the graph along a cut
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem induced_rank (hr : ranked H X 2) (U : Finset V) : ranked (induced H U) U 2 := by
  intro E he
  obtain ⟨he,hs⟩ := mem_filter.mp he
  exact ⟨(hr _ he).1,hs,(hr _ he).2.2⟩

theorem induced_agrees (H : Graph V) (U : Finset V) : Agrees H (induced H U) U := by
  intro i hi j hj
  exact ⟨fun h => mem_filter.mpr ⟨h,insert_subset hi (singleton_subset_iff.mpr hj)⟩,
    fun h => (mem_filter.mp h).1⟩

theorem induced_free (hf : Free H U) : Loopless (induced H U) := by
  intro i he
  obtain ⟨h,hs⟩ := mem_filter.mp he
  exact hf i (singleton_subset_iff.mp hs) h

def parts (H : Graph V) (A B : Finset V) := induced H A ∪ induced H B

theorem parts_sub (H : Graph V) (A B : Finset V) : parts H A B ⊆ induced H (A ∪ B) := by
  intro E he
  rcases mem_union.mp he with h|h
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1,Subset.trans (mem_filter.mp h).2 subset_union_left⟩
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,Subset.trans (mem_filter.mp h).2 subset_union_right⟩

theorem parts_free (H : Graph V) (A B : Finset V) :
    Loopless (induced H (A ∪ B) \ parts H A B) := by
  intro i h
  obtain ⟨he,hn⟩ := mem_sdiff.mp h
  obtain ⟨he,hs⟩ := mem_filter.mp he
  apply hn
  rcases mem_union.mp (singleton_subset_iff.mp hs) with ha|hb
  · exact mem_union_left _ (mem_filter.mpr ⟨he,singleton_subset_iff.mpr ha⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨he,singleton_subset_iff.mpr hb⟩)

theorem parts_cross (H : Graph V) (hd : Disjoint A B) (w : V → ℝ) :
    links (induced H (A ∪ B) \ parts H A B) w A B = links H w A B := by
  have hh : ∀ i ∈ A, ∀ j ∈ B, ({i,j} : Finset V) ∉ parts H A B := by
    intro i hi j hj h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp hd ((mem_filter.mp h).2 (by simp)) hj
    exact disjoint_left.mp hd hi ((mem_filter.mp h).2 (by simp))
  rw [links_keep w _ hh]
  exact ((induced_agrees H (A ∪ B)).links_eq subset_union_left subset_union_right w).symm

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

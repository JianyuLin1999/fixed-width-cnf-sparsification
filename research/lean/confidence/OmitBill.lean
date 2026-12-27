import SplitActive
import RepairSeparate

/-!
# A mixed test cover on the varying vertices

Buy the vertices used by any of the given covers, except for a
specified set S of varying vertices. Every edge still uncovered lies
entirely in S and has two distinct ends, so we can pay for it as a pair.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W S : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i : I}

theorem mixed_hits (hr : ranked H W 2) (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hs : S ⊆ living W f J) :
    Hits (induced H S) (outside H ((f i ∪ living W f J) \ S)) := by
  have hu (j : I) (hj : j ∈ J) : f j ⊆ f i ∪ living W f J := by
    intro a ha
    by_cases he : a ∈ f i
    · exact mem_union_left _ he
    exact mem_union_right _ (mem_filter.mpr ⟨(ho j).1 ha,⟨filter_subset _ _,
      fun h => (mem_omissions.mp (h hj)).2 ha⟩,⟨i,mem_omissions.mpr ⟨hi,he⟩⟩,a,rfl⟩)
  refine ⟨?_,fun E he => (induced_rank hr S E he).1⟩
  intro E he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  have hS (j : I) (hj : j ∈ J) (a : V) (ha : a ∈ E) (hf : a ∈ f j) : a ∈ S :=
    Classical.byContradiction fun hn => disjoint_left.mp hd ha (mem_sdiff.mpr ⟨hu j hj hf,hn⟩)
  obtain ⟨a,ha,hf⟩ := touches.mp (ho i).2.2 E he
  have hsa := hS i hi a ha hf
  obtain ⟨j,hj⟩ := (mem_filter.mp (hs hsa)).2.ne
  obtain ⟨hj,hn⟩ := mem_omissions.mp hj
  obtain ⟨b,hb,hg⟩ := touches.mp (ho j).2.2 E he
  have hne : a ≠ b := fun h => hn (h.symm ▸ hg)
  have hp : ({a,b} : Finset V) = E := by
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [card_pair hne]
    exact (hr E he).2.2
  refine ⟨E,mem_filter.mpr ⟨he,?_⟩,Subset.rfl⟩
  rw [←hp]
  exact insert_subset hsa (singleton_subset_iff.mpr (hS j hj b hb hg))

theorem mixed_bill (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hs : S ⊆ living W f J) :
    2 * (mass w S - mass w (living W f J \ f i)) ≤ links H w S S := by
  have hf : Free H S := by
    intro a ha he
    obtain ⟨j,hj⟩ := (mem_filter.mp (hs ha)).2.ne
    obtain ⟨b,hb,hg⟩ := touches.mp (ho j).2.2 _ he
    exact (mem_omissions.mp hj).2 ((mem_singleton.mp hb) ▸ hg)
  have hp : links (induced H S) w S S = 2 * Fragments.price w (induced H S) :=
    cross_total (induced_rank hr S) (induced_free hf) w
  rw [(induced_agrees H S).links_eq Subset.rfl Subset.rfl,hp]
  have hb := outside_budget hw hc _ _ (mixed_hits hr ho hi hs)
  have hm : S ⊆ f i ∪ living W f J := hs.trans subset_union_right
  have hu : ((living W f J) \ f i) ∪ f i = f i ∪ living W f J := by
    ext a
    simp only [mem_union,mem_sdiff]
    tauto
  rw [sum_sdiff_eq_sub hm,←hu,sum_union disjoint_sdiff_self_right.symm] at hb
  unfold mass
  linarith only [hb,(ho i).2.1]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

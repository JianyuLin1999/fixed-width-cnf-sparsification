import ThetaGraph

/-!
# Few low indegrees when two vertices have indegree zero
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

namespace Seven
variable {J : site → Graph site}

def emptyHeads (J : site → Graph site) := world.filter (fun v => (J v).card = 0)
def lightHeads (J : site → Graph site) := world.filter (fun v => (J v).card = 1)

theorem empty_bound (hj : Points world net J) : (emptyHeads J).card ≤ 2 := by
  refine small fun E he hs => ?_
  obtain ⟨v,hv,hE⟩ := hj.1 E he
  have hh := (mem_filter.mp (hs (hj.2 v hv E hE).1)).2
  exact (card_pos.mpr (show (J v).Nonempty from ⟨E,hE⟩)).ne' hh

theorem light_bound (hj : Points world net J) (hz : (emptyHeads J).card = 2) :
    (lightHeads J).card ≤ 1 := by
  by_contra! h
  obtain ⟨T,_,ht,hc⟩ := exists_subsuperset_card_eq (empty_subset (lightHeads J))
    (by simp : (∅ : Finset site).card ≤ 2) h
  have hd : Disjoint (emptyHeads J) T := by
    apply disjoint_left.mpr
    intro v hv hw
    have hn : (J v).card = 0 := (mem_filter.mp hv).2
    have hm : (J v).card = 1 := (mem_filter.mp (ht hw)).2
    omega
  have hh := sample4 (emptyHeads J ∪ T) (mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_union_of_disjoint hd,hz,hc]⟩)
  have hs : induced net (emptyHeads J ∪ T) ⊆ T.biUnion J := by
    intro E he
    obtain ⟨hm,hu⟩ := mem_filter.mp he
    obtain ⟨v,hv,hE⟩ := hj.1 E hm
    rcases mem_union.mp (hu (hj.2 v hv E hE).1) with hn|hn
    · exact ((card_pos.mpr (show (J v).Nonempty from ⟨E,hE⟩)).ne'
        (mem_filter.mp hn).2).elim
    exact mem_biUnion.mpr ⟨v,hn,hE⟩
  have ht' := (hh.trans (card_le_card hs)).trans card_biUnion_le
  rw [sum_congr rfl (g:=fun _ => 1) (fun i hi => (mem_filter.mp (ht hi)).2),
    sum_const,hc] at ht'
  norm_num at ht'

theorem light_disjoint (J : site → Graph site) : Disjoint (emptyHeads J) (lightHeads J) := by
  apply disjoint_left.mpr
  intro v hv hw
  have hn : (J v).card = 0 := (mem_filter.mp hv).2
  have hm : (J v).card = 1 := (mem_filter.mp hw).2
  omega

theorem low_total (J : site → Graph site) : (emptyHeads J).card + (lightHeads J).card ≤ 7 := by
  rw [←card_union_of_disjoint (light_disjoint J)]
  exact (card_le_card (subset_univ _)).trans_eq seven

end Seven



end
end Flagship.Containers.Routing

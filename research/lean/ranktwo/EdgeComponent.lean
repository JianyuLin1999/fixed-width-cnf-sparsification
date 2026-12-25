import EdgeRectangle

/-!
# Splitting off a complete bipartite component around any edge
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

open scoped FinsetFamily
variable {L R : Finset V}

theorem pair_flip (h : ({i,j} : Finset V) ∈ H) : ({j,i} : Finset V) ∈ H := by
  rw [pair_comm]; exact h

theorem ClosedPairs.separate (h : ClosedPairs H) (ho : Loopless H)
    (hij : ({i,j} : Finset V) ∈ H) :
    Disjoint (adj H W i) (adj H W j) := by
  intro _ hs ht x hx
  exact False.elim (ho x (by
    simpa using h i j x x hij (adj_mem.mp (hs hx)).2 (adj_mem.mp (ht hx)).2))

theorem ClosedPairs.neighbors (h : ClosedPairs H) (hij : ({i,j} : Finset V) ∈ H)
    (hx : v ∈ adj H W i) : adj H W v = adj H W j := by
  ext y
  rw [adj_mem,adj_mem]
  exact ⟨fun hy => ⟨hy.1,h i v j y (adj_mem.mp hx).2 hij hy.2⟩,
    fun hy => ⟨hy.1,h i j v y hij (adj_mem.mp hx).2 hy.2⟩⟩

theorem complete_mem (hi : i ∈ L) (hj : j ∈ R) : ({i,j}:Finset V) ∈ singles L ⊻ singles R :=
  mem_sups.mpr ⟨{i},mem_image_of_mem _ hi,{j},mem_image_of_mem _ hj,by simp [sup_eq_union]⟩

theorem component (hr : ranked H W 2) (ho : Loopless H) (h : ClosedPairs H)
    (hij : ({i,j} : Finset V) ∈ H) :
    H = (singles (adj H W i) ⊻ singles (adj H W j)) ∪ outside H (adj H W i ∪ adj H W j) := by
  ext E
  rw [mem_union]
  constructor
  · intro he
    by_cases hd : Disjoint E (adj H W i ∪ adj H W j)
    · exact Or.inr (mem_filter.mpr ⟨he,hd⟩)
    obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp hd
    obtain ⟨y,hy,rfl⟩ := pair_of_mem hr ho he hx
    left
    rcases mem_union.mp hs with hi|hj
    · rw [h.neighbors hij hi] at hy
      exact complete_mem hi hy
    rw [h.neighbors (pair_flip hij) hj] at hy
    rw [pair_comm]
    exact complete_mem hy hj
  rintro (he|he)
  · obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    simpa only [sup_eq_union,singleton_union] using
      h i j x y hij (adj_mem.mp hx).2 (adj_mem.mp hy).2
  exact (mem_filter.mp he).1

theorem separated_neighbors
    (h : ClosedPairs H) (hij : ({i,j} : Finset V) ∈ H)
    (hv : v ∈ W \ (adj H W i ∪ adj H W j)) :
    Disjoint (adj H W v) (adj H W i ∪ adj H W j) := by
  refine disjoint_left.mpr fun x hx ht => (mem_sdiff.mp hv).2 ?_
  have hy : v ∈ adj H W x :=
    adj_mem.mpr ⟨(mem_sdiff.mp hv).1,pair_flip (adj_mem.mp hx).2⟩
  rcases mem_union.mp ht with ha|ha
  · rw [h.neighbors hij ha] at hy
    exact mem_union_right _ hy
  rw [h.neighbors (pair_flip hij) ha] at hy
  exact mem_union_left _ hy

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

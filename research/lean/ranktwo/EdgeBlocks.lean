import EdgeComponent

/-!
# Unit sides and a decomposition by vertex-disjoint blocks
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

open scoped FinsetFamily

/-- A disjoint union of m complete bipartite graphs whose two sides each
weigh one, with an arbitrary set of isolated vertices. -/
inductive Blocks (w : V → ℝ) : Finset V → Graph V → ℕ → Prop where
  | empty (U : Finset V) : Blocks w U ∅ 0
  | add {U L R : Finset V} {G : Graph V} {m : ℕ} (rest : Blocks w U G m)
      (sides : Disjoint L R) (fresh : Disjoint (L ∪ R) U)
      (left : ∑ v ∈ L, w v = 1) (right : ∑ v ∈ R, w v = 1) :
      Blocks w ((L ∪ R) ∪ U) ((singles L ⊻ singles R) ∪ G) (m+1)

theorem ClosedPairs.restrict (h : ClosedPairs H) (S : Finset V) :
    ClosedPairs (outside H S) := by
  intro i j x y hij hix hjy
  refine mem_filter.mpr ⟨h _ _ _ _ (mem_filter.mp hij).1
    (mem_filter.mp hix).1 (mem_filter.mp hjy).1,?_⟩
  refine disjoint_left.mpr fun z hz => ?_
  rcases mem_insert.mp hz with rfl|hz
  · exact disjoint_left.mp (mem_filter.mp hix).2 (by simp)
  obtain rfl := mem_singleton.mp hz
  exact disjoint_left.mp (mem_filter.mp hjy).2 (by simp)

theorem keep_neighbors (hv : v ∈ W \ S) (h : Disjoint (adj H W v) S) :
    adj (outside H S) (W \ S) v = adj H W v := by
  ext y
  rw [adj_mem,adj_mem]
  constructor
  · exact fun hy => ⟨(mem_sdiff.mp hy.1).1,(mem_filter.mp hy.2).1⟩
  intro hy
  have hn := disjoint_left.mp h (adj_mem.mpr hy)
  refine ⟨mem_sdiff.mpr ⟨hy.1,hn⟩,mem_filter.mpr ⟨hy.2,?_⟩⟩
  simpa only [disjoint_insert_left,disjoint_singleton_left] using And.intro (mem_sdiff.mp hv).2 hn

theorem split_blocks {H : Graph V} {W : Finset V}
    (hr : ranked H W 2) (ho : Loopless H) (hd : UnitDegrees H W w) (h : ClosedPairs H) :
    ∃ m, Blocks w W H m := by
  rcases eq_empty_or_nonempty H with rfl|⟨E,he⟩
  · exact ⟨0,.empty _⟩
  obtain ⟨i,hi⟩ := (hr E he).1
  obtain ⟨j,hj,rfl⟩ := pair_of_mem hr ho he hi
  let S := adj H W i ∪ adj H W j
  have hs : S ⊆ W := union_subset (adj_sub _ _ _) (adj_sub _ _ _)
  have ho' : Loopless (outside H S) := fun v hv => ho _ (mem_filter.mp hv).1
  have hd' : UnitDegrees (outside H S) (W \ S) w := by
    intro v y hv
    have hv' := (pair_in (outside_rank hr S).base hv).1
    rw [deg,keep_neighbors hv' (separated_neighbors h he hv')]
    exact hd v y (mem_filter.mp hv).1
  have hl : #(W \ S) < #W := by
    have h₁ : 0 < #S := card_pos.mpr ⟨j,mem_union_left _ hj⟩
    have h₂ := card_le_card hs
    rw [card_sdiff_of_subset hs]
    omega
  obtain ⟨m,hm⟩ := split_blocks (outside_rank hr S) ho' hd' (h.restrict S)
  have ha := Blocks.add hm (h.separate ho he (W:=W)) disjoint_sdiff_self_right
    (hd i j he) (hd j i (pair_flip he))
  rw [union_sdiff_of_subset hs,←component hr ho h he] at ha
  exact ⟨m+1,ha⟩
termination_by #W

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

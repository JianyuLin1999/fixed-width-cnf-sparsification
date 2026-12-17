import AxisPrice

/-!
# Failure of the local one-point deletion test
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


def lane (x : Board I B) (i : I) := univ.filter fun y : Board I B => ∀ j, j ≠ i → y j = x j

theorem lane_mem (hy : y ∈ edge x i a) : y ∈ lane x i :=
  mem_filter.mpr ⟨mem_univ _,(edge_mem.mp hy).1⟩

theorem same (hk : 3 ≤ Fintype.card B) (he : E ∈ family I B) (hs : E ⊆ lane x i) :
    ∃ b, E = edge x i b := by
  obtain ⟨y,j,b,rfl⟩ := in_all.mp he
  have h := plenty hk y j b
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (show 1 < (edge y j b).card by omega)
  have hji : j = i := by
    by_contra hn
    refine hne (funext fun l => ?_)
    by_cases hl : l = j
    · have h₁ := (mem_filter.mp (hs hu)).2 l (hl ▸ hn)
      have h₂ := (mem_filter.mp (hs hv)).2 l (hl ▸ hn)
      exact h₁.trans h₂.symm
    · have h₁ := (edge_mem.mp hu).1 l hl
      have h₂ := (edge_mem.mp hv).1 l hl
      exact h₁.trans h₂.symm
  subst j
  have h' := (mem_filter.mp (hs hu)).2
  have he : u ∈ edge x i b := edge_mem.mpr ⟨h',(edge_mem.mp hu).2⟩
  exact ⟨b,(center hu b).trans (center he b).symm⟩

theorem survives (hk : 3 ≤ Fintype.card B) (hv : y ∈ edge x i a) :
    Legal (family I B) (insert y (lane x i \ edge x i a)) := by
  intro F hf h'
  have he : F ⊆ lane x i := h'.trans (insert_subset (lane_mem hv) sdiff_subset)
  obtain ⟨b,rfl⟩ := same hk hf he
  have hu : edge x i a ∩ edge x i b ⊆ {y} := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_inter.mp hz
    exact mem_singleton.mpr ((mem_insert.mp (h' hb)).resolve_right
      (fun h => (mem_sdiff.mp h).2 ha))
  have h2 := card_le_card hu
  rw [card_singleton] at h2
  by_cases hn : a = b
  · rw [hn,inter_self] at h2
    have := plenty hk x i b
    omega
  · rw [overlap_card hn] at h2; omega

theorem failure (hk : 3 ≤ Fintype.card B) (x : Board I B) (i : I) (a : B) :
    ¬ Exposed (family I B) := by
  intro hh
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (edge x i a).card from
    lt_trans (by decide) (plenty hk x i a))
  have hl := (survives hk hu).mono (subset_insert ..)
  obtain ⟨v,hv,h'⟩ := hh _ hl _ (edge_in x i a)
  have he := h'.resolve_left (not_not.mpr (survives hk hv))
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show (labels (v i)).card < (univ : Finset B).card by rw [labels_two,card_univ]; omega)
  apply he _ (edge_in x i b)
  intro w hw
  by_cases hn : w ∈ edge x i a
  · have hvw : w ≠ v := fun h => hb ((edge_mem.mp (show v ∈ edge x i b from h ▸ hw)).2)
    exact mem_union_right _ (mem_erase.mpr ⟨hvw,hn⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨lane_mem hw,hn⟩)

end
end Flagship.Containers.Routing.Cross.Axis

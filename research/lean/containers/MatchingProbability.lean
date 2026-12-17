import ConditionalTest

/-!
# Insertion into a matching of disjoint blocks
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable {I J : Type*} [DecidableEq V] {s : Finset I} {t : Finset J} {f : I → Finset V} {g : J → Finset V} {A X Y E : Finset V}


def avoids (s : Finset I) (f : I → Finset V) (X : Finset V) := ∀ i ∈ s, ¬ f i ⊆ X

def side (p : ℝ) (s : Finset I) (f : I → Finset V) (A : Finset V) :=
  ∏ i ∈ s, (1-p^(f i \ A).card)

theorem sub_strip : E ⊆ Y ∪ A ↔ E \ A ⊆ Y := by
  constructor
  · intro h v hv
    obtain ⟨he,ha⟩ := mem_sdiff.mp hv
    exact (mem_union.mp (h he)).resolve_right ha
  intro h v hv
  by_cases ha : v ∈ A
  · exact mem_union_right _ ha
  exact mem_union_left _ (h (mem_sdiff.mpr ⟨hv,ha⟩))

theorem single (p : ℝ) (E A : Finset V) :
    prodAvg p E (fun X => mark (¬E ⊆ X ∪ A)) = 1 - p^(E \ A).card := by
  have h : (fun X => mark (¬E ⊆ X ∪ A)) =
      (fun X => 1-mark (E \ A ⊆ X)) := by
    funext X
    rw [sub_strip]
    by_cases hh : E \ A ⊆ X <;> simp [hh]
  rw [h,sub p E (fun _ => 1) (fun X => mark (E \ A ⊆ X)),const,present p _ _ sdiff_subset]

theorem cut_left (h : Disjoint E Y) : E ⊆ X ∪ Y ∪ A ↔ E ⊆ X ∪ A := by
  constructor
  · intro he v hv
    rcases mem_union.mp (he hv) with hh|hh
    · exact mem_union_left _ ((mem_union.mp hh).resolve_right (disjoint_left.mp h hv))
    exact mem_union_right _ hh
  intro he
  exact he.trans (union_subset_union subset_union_left Subset.rfl)

theorem avoids_split [DecidableEq I] {v : I} (hd : Disjoint (f v) (s.biUnion f))
    (hx : X ⊆ f v) (hy : Y ⊆ s.biUnion f) :
    avoids (insert v s) f (X ∪ Y ∪ A) ↔ ¬f v ⊆ X ∪ A ∧ avoids s f (Y ∪ A) := by
  have hn : f v ⊆ X ∪ Y ∪ A ↔ f v ⊆ X ∪ A := cut_left (hd.mono_right hy)
  have hm (i) (hi : i ∈ s) : f i ⊆ X ∪ Y ∪ A ↔ f i ⊆ Y ∪ A := by
    rw [union_comm X Y]
    exact cut_left (hd.symm.mono (fun _ hh => mem_biUnion.mpr ⟨_,hi,hh⟩) hx)
  simp only [avoids,forall_mem_insert,hn]
  constructor
  · exact fun h => ⟨h.1,fun i hi hs => h.2 i hi ((hm i hi).mpr hs)⟩
  exact fun h => ⟨h.1,fun i hi hs => h.2 i hi ((hm i hi).mp hs)⟩

theorem matching (p : ℝ) (A : Finset V) (hd : (↑s : Set I).PairwiseDisjoint f) :
    prodAvg p (s.biUnion f) (fun Y => mark (avoids s f (Y ∪ A))) = side p s f A := by
  induction s using Finset.induction_on with
  | empty => simp [avoids,side]
  | insert v s hv ih =>
    have hs : (↑s : Set I).PairwiseDisjoint f :=
      fun i hi j hj => hd (mem_insert_of_mem hi) (mem_insert_of_mem hj)
    have hh : Disjoint (f v) (s.biUnion f) :=
      (disjoint_biUnion_right _ _ _).mpr fun i hi => hd (mem_insert_self _ _)
        (mem_insert_of_mem hi) (fun he => hv (he ▸ hi))
    rw [biUnion_insert,factor p hh _ (fun X => mark (¬f v ⊆ X ∪ A))
      (fun Y => mark (avoids s f (Y ∪ A))),single,ih hs,side,side,prod_insert hv]
    intro X hx Y hy
    rw [avoids_split hh hx hy]
    by_cases h : f v ⊆ X ∪ A <;> simp [h]

end
end Flagship.Containers.Test

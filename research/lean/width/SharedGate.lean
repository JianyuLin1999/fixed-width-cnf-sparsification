import Projected

/-!
# One bit per pattern, for arbitrary signed rows

The new bit certifies the conjunction of a remaining pattern and a row.
The forward implications have width two. At width three or higher we
also require the reverse implication, making every completion unique.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X A : Type} {k : ℕ}

def holds (x : Assignment X) (C : Clause X) : Prop := ∃ l ∈ C, x l.1 = l.2
def left (l : Lit X) : Lit (X ⊕ A) := (.inl l.1,l.2)
def pos (a : A) : Lit (X ⊕ A) := (.inr a,true)
def neg (a : A) : Lit (X ⊕ A) := (.inr a,false)
def flip (l : Lit X) : Lit X := (l.1,!l.2)

theorem sat_union [DecidableEq (Clause X)] (G F : CNF X) (x : Assignment X) :
    Sat (G ∪ F) x ↔ Sat G x ∧ Sat F x := by
  exact ⟨fun h => ⟨fun C hc => h _ (mem_union_left _ hc),fun C hc => h _ (mem_union_right _ hc)⟩,
    fun h C hc => (mem_union.mp hc).elim (h.1 C) (h.2 C)⟩

theorem width_union [DecidableEq (Clause X)] {G F : CNF X} (h : Width G k) (g : Width F k) : Width (G ∪ F) k :=
  fun C hc => (mem_union.mp hc).elim (h C) (g C)

theorem sat_multi [DecidableEq (Clause X)] {I : Type} {S : Finset I} {G : I → CNF X} {x : Assignment X} :
    Sat (S.biUnion G) x ↔ ∀ i ∈ S, Sat (G i) x := by
  constructor
  · exact fun h i hi C hc => h C (mem_biUnion.mpr ⟨i,hi,hc⟩)
  intro h C hc
  obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
  exact h i hi C hc

def gate (k : ℕ) (l : Lit X) (a b : A) : CNF (X ⊕ A) :=
  {{neg a,left l},{neg a,pos b}} ∪
    (if 3 ≤ k then {{pos a,left (flip l),neg b}} else ∅)

theorem gate_spec (k : ℕ) (l : Lit X) (a b : A) (x : Assignment X) (y : Assignment A) :
    Sat (gate k l a b) (Sum.elim x y) ↔
      (y a = true → x l.1 = l.2 ∧ y b = true) ∧
      (3 ≤ k → x l.1 = l.2 → y b = true → y a = true) := by
  rw [gate,sat_union]
  by_cases h : 3 ≤ k
  · rw [if_pos h]
    simp only [Sat,forall_mem_insert,exists_mem_insert,mem_singleton,forall_eq,exists_eq_left]
    simp only [pos,neg,left,flip,Sum.elim_inl,Sum.elim_inr]
    cases y a <;> cases y b <;> cases x l.1 <;> cases l.2 <;> simp [h]
  rw [if_neg h]
  simp only [Sat,forall_mem_insert,exists_mem_insert,mem_singleton,forall_eq,exists_eq_left]
  simp only [pos,neg,left,Sum.elim_inl,Sum.elim_inr]
  cases y a <;> simp [h]

theorem gate_count (k : ℕ) (l : Lit X) (a b : A) : (gate k l a b).card ≤ 3 := by
  apply (card_union_le _ _).trans
  have ht : (if 3 ≤ k then ({{pos a,left (flip l),neg b}} : CNF (X ⊕ A)) else ∅).card ≤ 1 := by
    split <;> simp
  apply (Nat.add_le_add (card_insert_le _ _) ht).trans
  simp

theorem gate_width (hk : 2 ≤ k) (l : Lit X) (a b : A) : Width (gate k l a b) k := by
  apply width_union
  · intro C hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl <;> exact (card_insert_le _ _).trans (by simpa using hk)
  split
  · rename_i h
    intro C hc
    rw [mem_singleton.mp hc]
    apply (card_insert_le _ _).trans
    exact (Nat.add_le_add_right (card_insert_le _ _) 1).trans (by simpa using h)
  simp [Width]

end
end Flagship.Grouping

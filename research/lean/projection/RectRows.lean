import Mathlib

/-!
# A bipartite graph, its slices and the cost of removing vertices

We describe a rectangle by the two sets of omitted vertices.
All graph sizes count edges once, even when the sample has repetitions.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section

abbrev Matrix (L R : Type) := Finset (L × R)
variable {L R : Type} {G H : Matrix L R} {U : Finset L} {V : Finset R}

def rows (G : Matrix L R) (a : L) : Finset R :=
  (G.filter fun e => e.1 = a).image Prod.snd

@[simp] theorem row_mem {a : L} {b : R} :
    b ∈ rows G a ↔ (a,b) ∈ G := by
  simp [rows]

def fibre {S T : Type} (f : S → T) (G : Finset S) (a : T) := G.filter fun e => f e = a

theorem row_size (G : Matrix L R) (a : L) : (rows G a).card = (fibre Prod.fst G a).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

def conflict (G : Matrix L R) (U : Finset L) (V : Finset R) := G ∩ (U ×ˢ V)
def remain (G : Matrix L R) (U : Finset L) (V : Finset R) :=
  G.filter (fun e => e.1 ∉ U ∧ e.2 ∉ V)

@[simp] theorem mem_conflict {e : L × R} :
    e ∈ conflict G U V ↔ e ∈ G ∧ e.1 ∈ U ∧ e.2 ∈ V := by simp [conflict]

@[simp] theorem mem_remain {e : L × R} :
    e ∈ remain G U V ↔ e ∈ G ∧ e.1 ∉ U ∧ e.2 ∉ V := by simp [remain]

theorem remain_subset (G : Matrix L R) (U : Finset L) (V : Finset R) : remain G U V ⊆ G :=
  filter_subset _ _

theorem conflict_rows (G : Matrix L R) (U : Finset L) (V : Finset R) :
    (conflict G U V).card = ∑ a ∈ U, (rows G a ∩ V).card := by
  have ht : Set.MapsTo (Prod.fst : L × R → L) (↑(conflict G U V)) (↑U) := by
    intro e he
    exact (mem_conflict.mp (show e ∈ conflict G U V from he)).2.1
  rw [card_eq_sum_card_fiberwise ht]
  refine sum_congr rfl fun a ha => ?_
  rw [← show rows (conflict G U V) a = rows G a ∩ V by ext; simp [ha], row_size]
  rfl

theorem remain_rows (G : Matrix L R) (U : Finset L) (V : Finset R) (a : L) :
    rows (remain G U V) a = if a ∈ U then ∅ else rows G a \ V := by
  split_ifs with h <;> ext <;> simp [h]

section
variable {S T : Type} {f : S → T} {P : Finset S} {B : ℕ}

def limited (f : S → T) (B : ℕ) (P : Finset S) : Prop :=
  ∀ a, (fibre f P a).card ≤ B

theorem limited.cut (h : limited f B P) (D : Finset T) :
    (P.filter fun e => f e ∈ D).card ≤ D.card*B := by
  have ht : Set.MapsTo f (↑(P.filter fun e => f e ∈ D)) (↑D) := fun _ he => (mem_filter.mp he).2
  rw [card_eq_sum_card_fiberwise ht]
  refine (sum_le_sum (g:=fun _ => B) fun a _ =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h a)).trans ?_
  simp

theorem limited.total [Fintype T] (h : limited f B P) :
    P.card ≤ Fintype.card T*B := by
  simpa using h.cut univ

theorem limited.add {e : S} (h : limited f B P) (hs : (fibre f P (f e)).card < B) :
    limited f B (insert e P) := by
  intro a
  by_cases he : f e = a
  · subst a
    rw [fibre,filter_insert,if_pos rfl]
    exact (card_insert_le _ _).trans (Nat.succ_le_of_lt hs)
  rw [fibre,filter_insert,if_neg he]
  exact h a

theorem cost_delete {B C : ℕ} (hl : limited Prod.fst B G) (hr : limited Prod.snd C G)
    (U : Finset L) (V : Finset R) :
    G.card ≤ (remain G U V).card + U.card*B + V.card*C := by
  let A := G.filter fun e => e.1 ∈ U
  let D := G.filter fun e => e.2 ∈ V
  have hh : G ⊆ remain G U V ∪ A ∪ D := by
    intro e he
    simp only [A,D,mem_union,mem_remain,mem_filter]
    tauto
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left (hl.cut U) _)) (hr.cut V)))

end
end
end Robust

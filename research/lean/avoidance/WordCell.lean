import WordTail

/-!
# The cells and their pairwise unions
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def cell (e : ι × J) := univ.filter fun x : ι → J => x e.1 = e.2

@[simp] theorem mem_cell {e : ι × J} {x : ι → J} : x ∈ cell e ↔ x e.1 = e.2 := by
  simp [cell]

theorem mem_holes (e : ι × J) (A : Finset (ι → J)) :
    e ∈ holes A ↔ Disjoint (cell e) A := by
  rw [disjoint_comm,disjoint_left]
  simp [holes]

theorem holes_empty : holes (∅ : Finset (ι → J)) = univ := by ext; simp [holes]

theorem holes_union {e : ι × J} {A B : Finset (ι → J)} :
    e ∈ holes (A ∪ B) ↔ e ∈ holes A ∧ Disjoint (cell e) B := by
  rw [mem_holes,mem_holes,disjoint_union_right]

variable [AddGroup J]

theorem cell_le (i : ι) (j l : J) : (cell (i,j)).card ≤ (cell (i,l)).card := by
  apply card_le_card_of_injOn (Equiv.addRight (fun _ : ι => -j + l))
    _ (Equiv.injective _).injOn
  intro x hx
  change x ∈ cell (i,j) at hx
  change x + _ ∈ cell (i,l)
  rw [mem_cell] at hx ⊢
  change x i = j at hx
  change x i + (-j+l) = l
  rw [hx,add_neg_cancel_left]

theorem cell_size (e : ι × J) :
    Fintype.card J * (cell e).card = Fintype.card (ι → J) := by
  obtain ⟨i,j⟩ := e
  have h := sum_card_fiberwise_eq_card_filter univ univ (fun x : ι → J => x i)
  have hl (l : J) : #{x : ι → J | x i = l} = (cell (i,j)).card :=
    le_antisymm (cell_le i l j) (cell_le i j l)
  simp_rw [hl] at h
  simpa using h

theorem cell_half [Nontrivial J] {e f : ι × J} (h : e ≠ f) :
    2*(cell e ∩ cell f).card ≤ (cell f).card := by
  have hc := card_sdiff_add_card_inter (cell f) (cell e)
  rw [inter_comm (cell f)] at hc
  suffices (cell e ∩ cell f).card ≤ (cell f \ cell e).card by omega
  obtain ⟨u,hu⟩ := exists_ne (0:J)
  let v (i : ι) : J := if i = e.1 then u else 0
  apply card_le_card_of_injOn (Equiv.addRight v) _ (Equiv.injective _).injOn
  intro x hx
  change x ∈ cell e ∩ cell f at hx
  obtain ⟨he,hf⟩ := mem_inter.mp hx
  rw [mem_cell] at he hf
  have hij : f.1 ≠ e.1 := by
    intro hij
    rw [hij,he] at hf
    exact h (Prod.ext hij.symm hf)
  change x + v ∈ cell f \ cell e
  simp [v,he,hf,hij,hu]

theorem cell_pair [Nontrivial J] {e f : ι × J} (h : e ≠ f) :
    2 * (cell e).card + (cell f).card ≤ 2 * (cell e ∪ cell f).card := by
  have := cell_half h
  have := card_union_add_card_inter (cell e) (cell f)
  omega

end
end Flagship.Containers.Routing.Sprinkle.Words

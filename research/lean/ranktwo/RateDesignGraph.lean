import RepairStability

/-!
# A finite graph with independent outgoing coordinates
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

abbrev Word (n m : ℕ) := Fin n → Fin m
abbrev Site (n m : ℕ) := Fin n × Word n m

def arc (x y : Site n m) : Prop := x.1 < y.1 ∧ (x.2 y.1).val = 0

def network (n m : ℕ) : Graph (Site n m) :=
  (univ.filter fun p : Site n m × Site n m => arc p.1 p.2).image fun p => {p.1,p.2}

def mass (n m : ℕ) (W : ℝ) (_ : Site n m) := W / ((n : ℝ) * (m : ℝ)^n)

theorem mass_pos (hn : 0 < n) (hm : 0 < m) (hw : 0 < W) (x : Site n m) :
    0 < mass n m W x := by unfold mass; positivity

theorem edge_cases {E : Finset (Site n m)} (h : E ∈ network n m) :
    ∃ x y, arc x y ∧ E = {x,y} := by
  obtain ⟨⟨x,y⟩,hy,he⟩ := mem_image.mp h
  exact ⟨x,y,(mem_filter.mp hy).2,he.symm⟩

theorem edge_iff (x y : Site n m) :
    {x,y} ∈ network n m ↔ arc x y ∨ arc y x := by
  have aux (u v : Site n m) (h : arc u v) : {u,v} ∈ network n m :=
    mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  constructor
  · intro h
    obtain ⟨u,v,hu,he⟩ := edge_cases h
    have hne : u ≠ v := fun he => (ne_of_lt hu.1) (congrArg Prod.fst he)
    have ha : u = x ∨ u = y := by simpa [←he] using (show u ∈ ({x,y} : Finset _) by rw [he]; simp)
    have hb : v = x ∨ v = y := by simpa using (show v ∈ ({x,y} : Finset _) by rw [he]; simp)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
  · rintro (h|h)
    · exact aux _ _ h
    · rw [pair_comm]
      exact aux _ _ h

theorem rank (n m : ℕ) : ranked (network n m) univ 2 := by
  intro E he
  obtain ⟨x,y,_,rfl⟩ := edge_cases he
  exact ⟨by simp,subset_univ _,card_le_two⟩

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

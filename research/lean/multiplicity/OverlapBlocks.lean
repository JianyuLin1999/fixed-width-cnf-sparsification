import PrintedModel

/-!
# One zero at most in each block of the input
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}

abbrev Word (t b : ℕ) := Fin t → Fin b

abbrev Pattern (t b : ℕ) := Fin t → Option (Fin b)

def pos (u : Fin t) (a : Fin b) : Fin (t*b) := finProdFinEquiv (u,a)

@[simp] theorem pos_eq : pos u a = pos v d ↔ u = v ∧ a = d := by
  simp [pos]

theorem positions (j : Fin (t*b)) : ∃ u a, j = pos u a := by
  obtain ⟨⟨u,a⟩,hj⟩ := (finProdFinEquiv (m:=t) (n:=b)).surjective j
  exact ⟨u,a,hj.symm⟩

def read (w : Pattern t b) : Assignment (t*b) := fun j =>
  let z : Fin t × Fin b := finProdFinEquiv.symm j
  decide (w z.1 ≠ some z.2)

@[simp] theorem read_pos (w : Pattern t b) :
    read w (pos u a) = true ↔ w u ≠ some a := by simp [read,pos]

@[simp] theorem zero_pos (w : Pattern t b) :
    read w (pos u a) = false ↔ w u = some a := by simp [read,pos]

def filled (z : Word t b) : Pattern t b := fun u => some (z u)

@[simp] theorem filled_at (z : Word t b) : filled z u = some (z u) := rfl

def edge (u : Fin t) (a d : Fin b) : Clause (t*b) :=
  {(pos u a,true),(pos u d,true)}

def blocks (t b : ℕ) : CNF (t*b) :=
  univ.biUnion fun u : Fin t =>
    univ.biUnion fun a : Fin b => (univ.erase a).image fun d => edge u a d

theorem in_blocks : c ∈ blocks t b ↔ ∃ u a d, d ≠ a ∧ edge u a d = c := by
  simp [blocks]

theorem two (t b : ℕ) : width 2 (blocks t b) := by
  intro c hc
  obtain ⟨u,a,d,_,rfl⟩ := in_blocks.mp hc
  exact (card_insert_le _ _).trans (by simp)

theorem used (t : ℕ) (hb : 2 ≤ b) : Paper.Occurring (blocks t b) := by
  constructor
  · intro c hc j _
    obtain ⟨u,a,d,_,rfl⟩ := in_blocks.mp hc
    simp [edge]
  intro j
  obtain ⟨u,a,rfl⟩ := positions j
  have h : 1 < (univ : Finset (Fin b)).card := by simp; omega
  obtain ⟨d,hd⟩ := exists_mem_ne h a
  refine ⟨edge u a d,in_blocks.mpr ⟨u,a,d,hd.2,rfl⟩,true,?_⟩
  simp [edge]

theorem edge_ok {A : Assignment (t*b)} :
    (∃ l ∈ edge u a d, A l.1 = l.2) ↔ A (pos u a) = true ∨ A (pos u d) = true := by
  simp [edge]

theorem at_most {A : Assignment (t*b)} :
    A ∈ sol (blocks t b) ↔
      ∀ u a d, A (pos u a) = false → A (pos u d) = false → a = d := by
  constructor
  · intro h u a d ha hd
    by_contra hn
    have hx := edge_ok.mp (h _ (in_blocks.mpr ⟨u,a,d,Ne.symm hn,rfl⟩))
    simp [ha,hd] at hx
  intro h c hc
  obtain ⟨u,a,d,hn,rfl⟩ := in_blocks.mp hc
  rw [edge_ok]
  by_contra! hy
  exact hn (h u d a (by simpa using hy.2) (by simpa using hy.1))

theorem legal (w : Pattern t b) : read w ∈ sol (blocks t b) := by
  apply at_most.mpr
  intro u a d h₁ h₂
  exact Option.some.inj (((zero_pos w).mp h₁).symm.trans ((zero_pos w).mp h₂))

end
end Flagship.Binary.Multiplicity

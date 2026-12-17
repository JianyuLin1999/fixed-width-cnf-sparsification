import WireRules

/-!
# Full Boolean gate equations as ternary clauses with unique witnesses
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}


/-- For each pair of incoming Boolean values, enforce the prescribed
outgoing value. This also covers repeated input lines and constant gates. -/
def clauseAt (p : Rule I G) (g : G) (b : Bool × Bool) : Clause (Port I G) :=
  { (p.2.1,!b.1), (p.2.2,!b.2), (Sum.inr g,p.1 b.1 b.2) }

def equations [Fintype G] (N : Net I G) : CNF (Port I G) :=
  univ.image fun p : G × (Bool × Bool) => clauseAt (N.1 p.1) p.1 p.2

theorem equations_card [Fintype G] (N : Net I G) :
    (equations N).card ≤ 4 * Fintype.card G := by
  refine card_image_le.trans ?_
  simp [Fintype.card_prod, Nat.mul_comm]

theorem equations_width [Fintype G] (N : Net I G) : Width (equations N) 3 := by
  intro C hc
  obtain ⟨p,_,rfl⟩ := mem_image.mp hc
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (by simp)) _)

theorem clauseAt_sat (p : Rule I G) (g : G) (b : Bool × Bool)
    (i : Assignment I) (s : Assignment G) :
    (∃ l ∈ clauseAt p g b, port i s l.1 = l.2) ↔
      (port i s p.2.1 = b.1 → port i s p.2.2 = b.2 → s g = p.1 b.1 b.2) := by
  simp only [clauseAt,mem_insert,mem_singleton,or_iff_not_imp_left]
  constructor
  · rintro ⟨l,hL,he⟩ hx hy
    have h₁ : l ≠ (p.2.1,!b.1) := by
      rintro rfl
      simp [hx] at he
    have h₂ : l ≠ (p.2.2,!b.2) := by
      rintro rfl
      simp [hy] at he
    rw [hL h₁ h₂] at he
    exact he
  intro h
  by_cases hx : port i s p.2.1 = b.1
  · by_cases hy : port i s p.2.2 = b.2
    · exact ⟨(Sum.inr g,p.1 b.1 b.2),fun _ _ => rfl,h hx hy⟩
    exact ⟨(p.2.2,!b.2),fun _ h' => (h' rfl).elim,Bool.eq_not_of_ne hy⟩
  exact ⟨(p.2.1,!b.1),fun h' => (h' rfl).elim,Bool.eq_not_of_ne hx⟩

theorem equations_sat [Fintype G] (N : Net I G) (i : Assignment I) (s : Assignment G) :
    Sat (equations N) (port i s) ↔ Runs N i s := by
  constructor
  · intro h g
    let b := (port i s (N.1 g).2.1,port i s (N.1 g).2.2)
    exact (clauseAt_sat (N.1 g) g b i s).mp (h _
      (mem_image_of_mem _ (mem_univ (g,b)))) rfl rfl
  intro h C hc
  obtain ⟨⟨g,b⟩,_,rfl⟩ := mem_image.mp hc
  apply (clauseAt_sat _ _ _ _ _).2
  intro hx hy
  rw [h g,step,hx,hy]

def source : Port I G → Atom (I ⊕ G)
  | .inl (.inl b) => .inl b
  | .inl (.inr i) => .inr (.inl i,true)
  | .inr g => .inr (.inr g,true)

theorem source_value (i : Assignment I) (s : Assignment G) :
    (fun p => value (Sum.elim i s) (source p)) = port i s := by
  funext p
  rcases p with (_|_)|_ <;> simp [port,source,value]

def constraints [Fintype G] (N : Net I G) : CNF (I ⊕ G) :=
  substCNF (equations N) source

theorem constraints_sat [Fintype G] (N : Net I G) (i : Assignment I) (s : Assignment G) :
    Sat (constraints N) (Sum.elim i s) ↔ Runs N i s := by
  rw [constraints,subst_sat,source_value,equations_sat]

end
end Typical.Circuit

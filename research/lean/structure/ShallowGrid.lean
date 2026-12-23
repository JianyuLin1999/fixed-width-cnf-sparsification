import ShallowBalance

/-!
# Grouping adjacent labels in a coordinate grid
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


variable {L : J → Row (B × Fin t) V}

def cells (L : J → Row (B × Fin t) V) (i : J) : Row B V :=
  fun x => univ.biUnion fun j => L i (x,j)

omit [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] in
theorem bundled (hb : Blocks (L i)) : Width (cells L i) (2*t) := by
  refine ⟨?_,?_⟩
  · intro x
    rw [cells,card_biUnion]
    · simp [hb.1,mul_comm]
    exact fun j _ k _ h => hb.2 (x,j) (x,k) (fun he => h (congrArg Prod.snd he))
  · intro x y h
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hv'
    exact h (congrArg Prod.fst (same_label hb hj hk))

omit [DecidableEq B] [Fintype J] [DecidableEq J] in
theorem sites (L : J → Row (B × Fin t) V) (i : J) :
    site (cells L i) = site (L i) := by
  ext v
  simp only [site,cells,mem_biUnion,mem_univ,true_and,Prod.exists]

omit [DecidableEq B] [DecidableEq J] in
theorem layout (hn : Network L m) : Layout (cells L) (2*t) m := by
  refine ⟨fun i => bundled (hn.1 i),?_,?_⟩
  · intro i j h
    rw [sites,sites]
    exact hn.2.1 i j h
  intro v
  simpa only [sites] using (show (univ.filter fun i => v ∈ site (L i)).card = m from hn.2.2 v)

abbrev Alphabet (k m t : ℕ) := Fin (Dense.size k (m^(2*t*k)))
abbrev Ground (k m t : ℕ) := Grid.Words (Fin (m^(2*t-1))) (Alphabet k m t × Fin t)

def table (k m t : ℕ) :=
  cells (Grid.net (B:=Alphabet k m t × Fin t) (I:=Fin (m^(2*t-1))))

theorem grid (k m t : ℕ) : Layout (table k m t) (2*t) (m^(2*t-1)) := by
  apply layout
  simpa only [Fintype.card_fin] using Grid.network (Fin (m^(2*t-1))) (Alphabet k m t × Fin t)

end
end Flagship.Containers.Routing.Traces.Rows

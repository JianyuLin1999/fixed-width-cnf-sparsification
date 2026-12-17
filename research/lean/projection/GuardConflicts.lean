import GuardPath

/-!
# All variables in a plan block connect to a single slot
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}
abbrev Places (k d g w l : ℕ) := forbidden k (solutions k d g w l)
variable {P : Finset (Finset (Var k d g w l))} {x y : Var k d g w l}


def Clash (x y : Var k d g w l) := ¬ Pair x y ∨ ¬ Pair y x

theorem conflict (h : Clash x y) : Full (Places k d g w l) k x y := by
  intro U hu hx hy
  apply mem_forbidden.mpr
  refine ⟨hu,fun hm => ?_⟩
  have hok := (base_iff.mp (mem_filter.mp hm).1).resolve_right (by omega)
  exact h.elim (fun hn => hn (hok x hx y hy)) (fun hn => hn (hok y hy x hx))

def headVar (g : ℕ) (j : Fin w) (z : Tag k d) (c : Fin l) : Var k d g w l :=
  Sum.inl (Sum.inl (j,z),c)

def poolVar (g : ℕ) (p : Pool k d) (u : Option (Fin w)) (c : Fin l) : Var k d g w l :=
  Sum.inl (Sum.inr (p,u),c)

theorem head_conflict (g : ℕ) (j : Fin w) (z : Tag k d) (c c' : Fin l) (i : Fin k) :
    Clash (headVar g j z c) (poolVar g (pool z i) none c') := by
  exact Or.inl (by simp [headVar,poolVar,Pair,agrees])

theorem option_conflict (g : ℕ) (j : Fin w) (p : Pool k d) (c c' : Fin l) :
    Clash (poolVar g p (some j) c) (poolVar g p none c') := by
  exact Or.inl (by simp [poolVar,Pair,owner])

theorem point_conflict (p : Pool k d) (c : Fin l) (b : Fin g) :
    Clash (poolVar g p (w:=w) none c) (Sum.inr (p,b)) := by
  exact Or.inl (by simp [poolVar,Pair,permits])

theorem Clash.flip (h : Clash x y) : Clash y x := Or.symm h

theorem propagate (hk : 2 ≤ k) (hn : k ≤ Fintype.card (Var k d g w l))
    (hc : Closed (Places k d g w l) P) (hx : Seen P k x) (h : Clash x y) : Seen P k y :=
  follow hc (conflict h) hx hk hn

theorem seen_pool (hk : 2 ≤ k) (hn : k ≤ Fintype.card (Var k d g w l))
    (hc : Closed (Places k d g w l) P)
    {j : Fin w} {z : Tag k d} {c : Fin l} (hx : Seen P k (headVar g j z c))
    (p : Pool k d) (c' : Fin l) : Seen P k (poolVar g p (w:=w) none c') := by
  by_cases h : p = pool z p.1
  · have he : Clash (headVar g j z c) (poolVar g p none c') :=
      Or.inl (fun he => by cases (show none = some j ↔ p = pool z p.1 from he.2).mpr h)
    exact propagate hk hn hc hx he
  have he : Clash (headVar g j z c) (poolVar g p (some j) c) :=
    Or.inl (by simp [headVar,poolVar,Pair,agrees,h])
  exact propagate hk hn hc (propagate hk hn hc hx he) (option_conflict g j p c c')

end
end Robust.Guards

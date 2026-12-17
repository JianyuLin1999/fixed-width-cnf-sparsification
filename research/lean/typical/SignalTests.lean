import GateEquations

/-!
# Keeping the leading term when the output is a family of clauses
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}


abbrev Tests (I : Type*) := CNF (Bit (Assignment I))

def Uses (D : Tests I) (S : Set (Bit (Assignment I))) : Prop :=
  ∀ C ∈ D, ∀ l ∈ C, l.1 ∈ S

def passes (D : Tests I) (i : Assignment I) : Prop := Sat D fun f => f i

theorem attach_tests {F : Finset (Bit (Assignment I))} {D : Tests I}
    (hu : Uses D (base variableBit ∪ (F : Set (Bit (Assignment I)))))
    (hw : Width D w) :
    ∃ P : CNF (I ⊕ F), P.card ≤ D.card ∧ Width P w ∧
      ∀ i, Sat P (Sum.elim i (fun f => f.val i)) ↔ passes D i := by
  let X := base variableBit ∪ (F : Set (Bit (Assignment I)))
  have pick (f : Bit (Assignment I)) : ∃ p : Atom (I ⊕ F),
      f ∈ X → ∀ i, value (Sum.elim i (fun g => g.val i)) p = f i := by
    by_cases hf : f ∈ X
    · obtain ⟨p,hp,-⟩ := wire hf
      refine ⟨source p,fun _ i => ?_⟩
      have he := congrFun (source_value i (fun g : F => g.val i)) p
      exact he.trans (hp i)
    exact ⟨.inl false,fun h => (hf h).elim⟩
  choose σ hσ using pick
  refine ⟨substCNF D σ,subst_card _ _,hw.subst _,fun i => ?_⟩
  rw [subst_sat]
  constructor
  · intro h C hc
    obtain ⟨l,hl,he⟩ := h C hc
    exact ⟨l,hl,(hσ l.1 (hu C hc l hl) i).symm.trans he⟩
  intro h C hc
  obtain ⟨l,hl,he⟩ := h C hc
  exact ⟨l,hl,(hσ l.1 (hu C hc l hl) i).trans he⟩

def Compiled (D : Tests I) (w p q : ℕ) : Prop :=
  ∃ (F : Finset (Bit (Assignment I))) (P : CNF (I ⊕ F)), F.card ≤ q ∧
    P.card ≤ p ∧ Width P w ∧ Unique P ∧
    ∀ i s, Sat P (Sum.elim i s) ↔ passes D i ∧ s = (fun f => f.val i)

theorem compile {S : Set (Bit (Assignment I))} (hs : Computes (base variableBit) S q)
    {D : Tests I} (hu : Uses D S) (hw : Width D w) (hw' : 3 ≤ w) :
    Compiled D w (D.card+4*q) q := by
  obtain ⟨F,hc,hd,t,hr⟩ := hs
  have hzero : (fun _ => false) ∈ base (variableBit (I:=I)) :=
    ⟨.inl false,rfl⟩
  obtain ⟨N,ht,hn⟩ := choose_net hr (z:=fun _ => false) (Or.inl hzero)
  obtain ⟨T,htc,htw,hT⟩ := attach_tests (F:=F) (D:=D) (fun C h l hl => hd (hu C h l hl)) hw
  let P := T ∪ constraints N
  have hex (i : Assignment I) (s : Assignment F) :
      Sat P (Sum.elim i s) ↔ passes D i ∧ s = (fun f => f.val i) := by
    have he : Sat P (Sum.elim i s) ↔ Sat T (Sum.elim i s) ∧ Runs N i s := by
      rw [← constraints_sat]
      simp only [P,Sat,mem_union,or_imp,forall_and]
    rw [he]
    constructor
    · rintro ⟨hd',hs'⟩
      have eq := ht.unique hs' (hn i).1
      exact ⟨(hT i).mp (eq ▸ hd'),eq⟩
    rintro ⟨h',rfl⟩
    exact ⟨(hT i).mpr h',(hn i).1⟩
  refine ⟨F,P,hc,?_,?_,?_,hex⟩
  · apply (card_union_le _ _).trans
    apply Nat.add_le_add htc
    apply (subst_card _ _).trans
    apply (equations_card _).trans
    simpa using Nat.mul_le_mul_left 4 hc
  · intro C h
    rcases mem_union.mp h with h|h
    · exact htw C h
    exact ((equations_width N).subst source C h).trans hw'
  · intro i y z hy hz
    exact ((hex i y).mp hy).2.trans ((hex i z).mp hz).2.symm

theorem unique_cnf {f : Bit (Assignment I)} (hf : size f q) :
    ∃ (F : Finset (Bit (Assignment I))) (P : CNF (I ⊕ F)),
      F.card ≤ q ∧ P.card ≤ 1+4*q ∧ Width P 3 ∧ Unique P ∧
      ∀ i, i ∈ Proj P ↔ f i = true := by
  let D : Tests I := {{(f,true)}}
  obtain ⟨F,P,hc,hP,hw,hU,ht⟩ := compile hf (D:=D) (w:=3) (by simp [Uses,D])
    (by simp [Width,D]) le_rfl
  refine ⟨F,P,hc,by simpa [D] using hP,hw,hU,fun i => ?_⟩
  change (∃ s, Sat P (Sum.elim i s)) ↔ _
  simp only [ht]
  simp [passes,D,Sat]

end
end Typical.Circuit

import PatternQuery
import SignalTests

/-!
# Shared helper circuits charged separately from the output tests
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {Q : Ω → Prop}

/-- Costs p and q count final clauses and shared Boolean gates separately.
The input domain may include proposed answers. -/
def Audit (S : Set (Bit Ω)) (P : Ω → Prop) (w p q : ℕ) : Prop :=
  ∃ (D : CNF (Bit Ω)) (T : Set (Bit Ω)),
    D.card ≤ p ∧ Width D w ∧ Computes S T q ∧
    (∀ C ∈ D, ∀ l ∈ C, l.1 ∈ T) ∧ (∀ ω, Sat D (fun f => f ω) ↔ P ω)

theorem Audit.mono (h : Audit S P w p q) (hs : S ⊆ T) (hp : p ≤ b) (hq : q ≤ c)
    (he : ∀ ω, P ω ↔ Q ω) : Audit T Q w b c := by
  obtain ⟨D,R,hD,hw,hr,hu,h⟩ := h
  exact ⟨D,R,hD.trans hp,hw,hr.mono hs Set.Subset.rfl hq,hu,
    fun ω => (h ω).trans (he ω)⟩

theorem Audit.prepend (h : Audit T P w p q) (hc : Computes S T m) :
    Audit S P w p (m+q) := by
  obtain ⟨D,R,hD,hw,hr,hu,h⟩ := h
  exact ⟨D,R,hD,hw,hc.thenDo hr,hu,h⟩

theorem Audit.conj (h : Audit S P w p q) (g : Audit S Q w l m) :
    Audit S (fun ω => P ω ∧ Q ω) w (p+l) (q+m) := by
  obtain ⟨D,R,hD,hw,hr,hu,h⟩ := h
  obtain ⟨F,T,hF,hw',ht,hu',g⟩ := g
  refine ⟨D ∪ F,R ∪ T,(card_union_le _ _).trans (Nat.add_le_add hD hF),?_,hr.both ht,?_,?_⟩
  · intro C hC
    exact (mem_union.mp hC).elim (hw C) (hw' C)
  · intro C hC a ha
    exact (mem_union.mp hC).imp (fun he => hu C he _ ha) (fun he => hu' C he _ ha)
  intro ω
  dsimp only
  rw [←h,←g]
  simp only [Sat,mem_union,or_imp,forall_and]

theorem Audit.series [Fintype I] {f : I → Ω → Prop} (h : ∀ i, Audit S (f i) w p q) :
    Audit S (fun ω => ∀ i, f i ω) w (Fintype.card I*p) (Fintype.card I*q) := by
  suffices ∀ A : Finset I, Audit S (fun ω => ∀ i ∈ A, f i ω) w (A.card*p) (A.card*q) by
    simpa using this univ
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp,by simp [Width],by simpa using given (Set.empty_subset S),
      by simp,by simp [Sat]⟩
  | @insert i A hi ih =>
    apply ((h i).conj ih).mono Set.Subset.rfl
    · simp [card_insert_of_notMem hi,Nat.add_mul,add_comm]
    · simp [card_insert_of_notMem hi,Nat.add_mul,add_comm]
    · intro ω; simp

theorem audit_test (h : TestsIn S P q) (hw : 1 ≤ w) : Audit S P w 1 q := by
  exact ⟨{{(truth P,true)}},{truth P},by simp,by simpa [Width] using hw,h,
    by simp,by simp [Sat]⟩

theorem Audit.encode {P : Assignment I → Prop}
    (h : Audit (base variableBit) P w p q) (hw : 3 ≤ w) :
    ∃ (F : Finset (Bit (Assignment I))) (D : CNF (I ⊕ F)),
      F.card ≤ q ∧ D.card ≤ p+4*q ∧ Width D w ∧ Unique D ∧
      ∀ i, i ∈ Proj D ↔ P i := by
  obtain ⟨D,T,hD,hW,hc,hu,h⟩ := h
  obtain ⟨F,U,hF,hU,hWU,hQ,hh⟩ := compile hc hu hW hw
  refine ⟨F,U,hF,hU.trans (Nat.add_le_add_right hD _),hWU,hQ,fun i => ?_⟩
  change (∃ s, Sat U (Sum.elim i s)) ↔ _
  simp only [hh]
  simp [passes,h]

end
end Typical.Circuit

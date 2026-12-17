import SignalLibrary

/-!
# Boolean formulas charged exactly per gate, with the empty cases included
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {Q : Ω → Prop}

def truth (P : Ω → Prop) : Bit Ω := fun ω => decide (P ω)

@[simp] theorem truth_iff (P : Ω → Prop) (ω : Ω) : truth P ω = true ↔ P ω := by simp [truth]
theorem iff_bit {x y : Bit Ω} (h : ∀ ω, x ω = true ↔ y ω = true) : x = y := by
  funext ω
  exact Bool.eq_iff_iff.mpr (h ω)

theorem iff_truth {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : truth P = truth Q :=
  iff_bit fun ω => by simpa using h ω

def TestsIn (S : Set (Bit Ω)) (P : Ω → Prop) (q : ℕ) := Made S (truth P) q

theorem TestsIn.rel (hx : TestsIn S P q) (h : ∀ ω, P ω ↔ Q ω) : TestsIn S Q q :=
  by unfold TestsIn;rw [←iff_truth h];exact hx

theorem TestsIn.more (hx : TestsIn S P q) (hs : S ⊆ T) : TestsIn T P q :=
  Computes.more hx hs

theorem TestsIn.weaken (hx : TestsIn S P q) (hs : q ≤ m) : TestsIn S P m :=
  Computes.weaken hx hs

theorem TestsIn.conj (hp : TestsIn S P q) (hq : TestsIn S Q m) :
    TestsIn S (fun ω => P ω ∧ Q ω) (q+m+1) := by
  have h : truth (fun ω => P ω ∧ Q ω) = act Bool.and (truth P) (truth Q) :=
    iff_bit fun _ => by simp [act]
  unfold TestsIn
  rw [h]
  exact oper _ hp hq

theorem TestsIn.disj (hp : TestsIn S P q) (hq : TestsIn S Q m) :
    TestsIn S (fun ω => P ω ∨ Q ω) (q+m+1) := by
  have h : truth (fun ω => P ω ∨ Q ω) = act Bool.or (truth P) (truth Q) :=
    iff_bit fun _ => by simp [act]
  unfold TestsIn
  rw [h]
  exact oper _ hp hq

theorem TestsIn.neg (hp : TestsIn S P q) :
    TestsIn S (fun ω => ¬P ω) (q+1) := by
  have h : truth (fun ω => ¬P ω) = fun ω => !truth P ω := by
    funext ω
    simp [truth]
  unfold TestsIn
  rw [h]
  exact unary _ hp

theorem TestsIn.same (hp : TestsIn S P q) (hq : TestsIn S Q m) :
    TestsIn S (fun ω => P ω ↔ Q ω) (q+m+1) := by
  have h : truth (fun ω => P ω ↔ Q ω) =
      act (fun b c => b == c) (truth P) (truth Q) := by
    apply iff_bit
    intro ω
    simp only [truth_iff,act,beq_iff_eq]
    rw [Bool.eq_iff_iff]
    simp
  unfold TestsIn
  rw [h]
  exact oper _ hp hq

theorem in_hand (h : truth P ∈ S) : TestsIn S P 0 := ready h

theorem recorded (h : x ∈ S) : TestsIn S (fun ω => x ω = true) 0 := by
  have he : truth (fun ω => x ω = true) = x := iff_bit fun _ => by simp
  exact in_hand (by rw [he];exact h)

theorem constant (hs : Known S) (P : Prop) : TestsIn S (fun _ => P) 0 :=
  in_hand (hs (decide P))

theorem some_on (hs : Known S) (A : Finset I) {f : I → Ω → Prop}
    (hf : ∀ i ∈ A, TestsIn S (f i) q) :
    TestsIn S (fun ω => ∃ i ∈ A, f i ω) (A.card*(q+1)) := by
  induction A using Finset.induction_on with
  | empty => simpa using constant hs False
  | @insert i A hi ih =>
    refine (((hf i (mem_insert_self _ _)).disj
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))).rel ?_).weaken ?_
    · intro ω
      simp
    rw [card_insert_of_notMem hi,Nat.add_mul]
    omega

theorem any_of [Fintype I] (hs : Known S) {f : I → Ω → Prop}
    (hf : ∀ i, TestsIn S (f i) q) :
    TestsIn S (fun ω => ∃ i, f i ω) (Fintype.card I*(q+1)) := by
  simpa using some_on hs univ (f:=f) (q:=q) (fun i _ => hf i)

theorem every_on (hs : Known S) (A : Finset I) {f : I → Ω → Prop}
    (hf : ∀ i ∈ A, TestsIn S (f i) q) :
    TestsIn S (fun ω => ∀ i ∈ A, f i ω) (A.card*(q+1)) := by
  induction A using Finset.induction_on with
  | empty => simpa using constant hs True
  | @insert i A hi ih =>
    refine (((hf i (mem_insert_self _ _)).conj
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))).rel ?_).weaken ?_
    · intro ω
      simp
    rw [card_insert_of_notMem hi,Nat.add_mul]
    omega

theorem all_of [Fintype I] (hs : Known S) {f : I → Ω → Prop}
    (hf : ∀ i, TestsIn S (f i) q) :
    TestsIn S (fun ω => ∀ i, f i ω) (Fintype.card I*(q+1)) := by
  simpa using every_on hs univ (f:=f) (q:=q) (fun i _ => hf i)

end
end Typical.Circuit

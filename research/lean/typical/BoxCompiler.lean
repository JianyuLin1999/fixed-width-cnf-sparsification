import FinalSweep
import SignalTests
import SignalLogic
import BudgetDictionary

/-!
# Compiling conjunctive side tests with shared wires and unique witnesses at width three or more
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color Flagship.Projected Flagship.Grouping
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
open Typical.Circuit

abbrev System (X : Type) := Finset (Book X)

def validSide (S : Finset X) (x : Assignment X) := ∀ u ∈ S, x u = true

def accept (T : Book X) (x : Assignment X) := ∃ S ∈ T, validSide S x

def passesAll (D : System X) (x : Assignment X) := ∀ T ∈ D, accept T x

def Based (D : System X) (B : Book X) (k : ℕ) := ∀ T ∈ D, T ⊆ B ∧ T.card ≤ k

def thinBook (B : Book X) (m : ℕ) := ∀ S ∈ B, S.card ≤ m

def sideBit (S : Finset X) := truth (validSide S)

def tests (D : System X) : Tests X := D.image (fun T => T.image fun S => (sideBit S,true))

omit [Fintype X] [DecidableEq X] in
theorem side_circuit (B : Book X) (h : thinBook B m) :
    Computes (base variableBit) (sideBit '' (B : Set (Finset X))) (B.card*m) := by
  apply parallel_on
  intro S hS
  have h₁ := every_on (known_base (variableBit (I:=X))) S (q:=0)
    (f:=fun u x => x u = true) (fun u _ => recorded (Circuit.input variableBit u))
  exact h₁.weaken (by simpa using h S hS)

theorem passes_tests (D : System X) (x : Assignment X) :
    passes (tests D) x ↔ passesAll D x := by
  simp [passes,tests,Sat,sideBit,passesAll,accept]

theorem compile_unique {B : Book X} {D : System X} {F : CNF X}
    (hb : Based D B k) (hs : thinBook B m) (hw : 3 ≤ k)
    (he : ∀ x, passesAll D x ↔ Sat F x) :
    Realizes F k (B.card*m) (D.card+4*(B.card*m)) := by
  have ht : Uses (tests D) (sideBit '' (B : Set (Finset X))) := by
    intro C hC l hl
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hC
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hl
    exact ⟨S,(hb T hT).1 hS,rfl⟩
  have hw' : Width (tests D) k := by
    intro C hC
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hC
    exact card_image_le.trans (hb T hT).2
  obtain ⟨A,P,hA,hP,hk,hU,hf⟩ := compile (side_circuit B hs) ht hw' hw
  refine ⟨A,inferInstance,P,by simpa,hP.trans (Nat.add_le_add_right card_image_le _),
    hk,?_,fun _ => hU⟩
  ext x
  simp [Proj,hf,passes_tests,he]

end
end Typical.Boxes

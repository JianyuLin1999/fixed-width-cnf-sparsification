import SignalLogic

/-!
# One addressed query with a shared pattern table and no per-row indicator cost
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}


/-- Individual comparison cost. No joint representation is assumed. -/
def Named (S : Set (Bit Ω)) (x : Ω → I) (c : ℕ) : Prop :=
  ∀ i, TestsIn S (fun ω => x ω = i) c

theorem Named.more {f : Ω → I} (hx : Named S f q) (he : S ⊆ T) :
    Named T f q := fun i => (hx i).more he

theorem Named.weaken {f : Ω → I} (hx : Named S f q) (he : q ≤ m) :
    Named S f m := fun i => (hx i).weaken he

theorem from_table [Fintype I] (hs : Known S) {f : Ω → I} (hf : Named S f q) (a : I → Prop) :
    TestsIn S (fun ω => a (f ω)) (Fintype.card I*(q+1)) := by
  let F := univ.filter a
  refine ((some_on hs F (f:=fun i ω => f ω = i) (fun i _ => hf i)).rel ?_).weaken ?_
  · intro ω
    simp [F]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

def tied (a : Ω → L) (x : Ω → Z) (i : L) (f : Z → Bool) :=
  truth fun ω => a ω = i ∧ f (x ω) = true

def circuitPrice (B l h c : ℕ) : ℕ :=
  l*2^h*(c+h*(c+1)+1) + B*(l+c+2)

theorem circuit_lookup [Fintype E] [Fintype L] [Fintype Z]
    (hs : Known S) {a : Ω → E} {b : Ω → L} {z : Ω → Z}
    (ha : Named S a c) (hb : Named S b c) (hz : Named S z c) (f : E → L → Z → Bool) :
    Made S (fun ω => f (a ω) (b ω) (z ω))
      (circuitPrice (Fintype.card E) (Fintype.card L) (Fintype.card Z) c) := by
  let sig := fun p : L × (Z → Bool) => tied b z p.1 p.2
  let T := S ∪ Set.range sig
  have pre : Computes S (Set.range sig)
      (Fintype.card L * 2^Fintype.card Z * (c+Fintype.card Z*(c+1)+1)) := by
    have h (p : L × (Z → Bool)) : Made S (sig p) (c+Fintype.card Z*(c+1)+1) :=
      (hb p.1).conj (from_table hs hz (fun i => p.2 i = true))
    simpa [Fintype.card_prod,Fintype.card_fun] using parallel h
  have hT : Known T := hs.add _
  have one (e : E) : TestsIn T (fun ω => f e (b ω) (z ω) = true) (Fintype.card L) := by
    have h (l : L) : TestsIn T (fun ω => b ω = l ∧ f e l (z ω) = true) 0 :=
      in_hand (Or.inr ⟨(l,f e l),rfl⟩)
    simpa using any_of hT h
  have run (e : E) : TestsIn T (fun ω => f e (b ω) (z ω) = true ∧ a ω = e)
      (Fintype.card L+c+1) := (one e).conj ((ha e).more Set.subset_union_left)
  have out := any_of hT run
  have he : truth (fun ω => ∃ e, f e (b ω) (z ω) = true ∧ a ω = e) =
      fun ω => f (a ω) (b ω) (z ω) := by
    apply iff_bit
    intro ω
    simp
  unfold TestsIn at out
  rw [he] at out
  exact pre.seq out

end
end Typical.Circuit

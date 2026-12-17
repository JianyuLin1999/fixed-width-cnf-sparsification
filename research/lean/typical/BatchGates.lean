import PortRequests

/-!
# Simultaneous lookup in a circuit, including the routing and decoding cost
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}
namespace Banks
variable [Fintype V] [Fintype X] [Fintype Z] [Fintype I] (Bnk : Banks X Z V)
variable {a : I → Ω → X} {z : I → Ω → Z}


omit [Fintype X] [Fintype V] [Fintype Z] in
theorem pick_known {z : I → Ω → Z} {U : Set (Bit Ω)} (ht : choices z univ ⊆ U) :
    ∀ i, Named U (z i) 0 := fun i => named_zero (fun _ h => ht (Set.mem_iUnion.mpr
      ⟨i,Set.mem_iUnion.mpr ⟨mem_univ i,h⟩⟩))

def gateCost (inputs rows dirs ports bundles l h c : ℕ) :=
  scheduleCost inputs rows dirs c +
    ports*circuitPrice bundles l h (dispatchCost inputs rows dirs c) +
    inputs*viaCost ports rows dirs c

include Bnk in
/-- All addresses are arbitrary functions of a common input. Comparisons
against one possible component of an address cost at most c gates apiece. -/
theorem batch_gates [LinearOrder Z] [Nonempty Z] [Fintype E] [Fintype L] [Fintype W]
    (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hj : Fintype.card I ≤ Fintype.card Z) (d : E × L × W)
    {b : I → Ω → E × L × W}
    (hb : ∀ i, Named S (fun ω => (b i ω).1) c)
    (hc : ∀ i, Named S (fun ω => (b i ω).2.1) c)
    (hd : ∀ i, Named S (fun ω => (b i ω).2.2) c) (f : X → E × L × W → Bool) :
    Computes S (Set.range (fun i ω => f (a i ω) (b i ω)))
      (gateCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) (Fintype.card V)
        (Fintype.card E) (Fintype.card L) (Fintype.card W) c) := by
  obtain ⟨z,hz,h₁⟩ := Bnk.schedule hs ha hj
  let T := S ∪ choices z univ
  have hT : Known T := hs.add _
  have hz' : ∀ i, Named T (z i) 0 := pick_known Set.subset_union_right
  have ha' : ∀ i, Named T (a i) c := fun i => (ha i).more Set.subset_union_left
  let out := Bnk.answers a z b d f
  have one (v : V) :
      Made T (out v) (circuitPrice (Fintype.card E) (Fintype.card L) (Fintype.card W)
        (dispatchCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c)) := by
    exact circuit_lookup hT
      (Bnk.dispatch hT ha' hz' hz d v (b:=b) (h:=Prod.fst)
        (fun i => (hb i).more Set.subset_union_left))
      (Bnk.dispatch hT ha' hz' hz d v (b:=b) (h:=fun p => p.2.1)
        (fun i => (hc i).more Set.subset_union_left))
      (Bnk.dispatch hT ha' hz' hz d v (b:=b) (h:=fun p => p.2.2)
        (fun i => (hd i).more Set.subset_union_left))
      (fun e l h => Bnk.write (fun x => f x (e,l,h)) v)
  have h₂ := parallel one
  let U := T ∪ Set.range out
  have bat (i : I) : Made U (fun ω => f (a i ω) (b i ω))
      (viaCost (Fintype.card V) (Fintype.card X) (Fintype.card Z) c) := by
    rw [←Bnk.decoded hz b d f i]
    exact Bnk.via_cost (u:=out) (hT.add (Set.range out)) (fun j => (ha' j).more Set.subset_union_left)
      (fun j => (hz' j).more Set.subset_union_left) (fun v => Or.inr ⟨v,rfl⟩) i
  have endgame := h₂.seq (parallel bat)
  rw [gateCost,add_assoc]
  exact h₁.seq endgame

end Banks

end
end Typical.Circuit

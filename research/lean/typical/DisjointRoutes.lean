import SelectAddress

/-!
# A greedy address router with a polynomial size Boolean realization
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


def fires (a : I → Ω → X) (z : I → Ω → Z) (i : I) (v : V) (ω : Ω) : Prop :=
  Bnk.ask (a i ω) (z i ω) v

def Clear (a : I → Ω → X) (z : I → Ω → Z) (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ v ω, Bnk.fires a z i v ω → Bnk.fires a z j v ω → i = j

def choices (z : I → Ω → Z) (J : Finset I) :=
  ⋃ i ∈ J, names (z i)

def permits (a : I → Ω → X) (z : I → Ω → Z) (J : Finset I) (i : I)
    (ω : Ω) (d : Z) : Prop :=
  ∀ j ∈ J, ¬∃ v, Bnk.ask (a i ω) d v ∧ Bnk.fires a z j v ω

omit [Fintype X] [Fintype I] in
theorem another (a : I → Ω → X) (z : I → Ω → Z)
    (J : Finset I) (hJ : J.card < Fintype.card Z) (i : I) (ω : Ω) :
    ∃ t, Bnk.permits a z J i ω t := by
  let bad (j : I) := univ.filter fun d => ∃ v, Bnk.ask (a i ω) d v ∧ Bnk.fires a z j v ω
  have h (j) : (bad j).card ≤ 1 := card_le_one.mpr fun _ ht _ hu =>
    Bnk.loss _ _ _ _ _ (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have hc : (J.biUnion bad).card < Fintype.card Z := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum fun j (_ : j ∈ J) => h j).trans_lt
    simpa using hJ
  by_contra! he
  have hs : univ ⊆ J.biUnion bad := by
    intro d _
    have hn := he d
    simp only [permits,not_forall,not_not] at hn
    obtain ⟨j,hj,hv⟩ := hn
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  exact hc.not_ge (by simpa using card_le_card hs)

def banCost (rows dirs c : ℕ) := rows * (rows*dirs) * (c+(c+0+1)+1+1)

def safeCost (inputs rows dirs c : ℕ) := inputs * (banCost rows dirs c+1)

def pickCost (inputs rows dirs c : ℕ) :=
  let b := safeCost inputs rows dirs c
  b + dirs*(b+3)+1

def scheduleCost (inputs rows dirs c : ℕ) := inputs * (dirs*pickCost inputs rows dirs c)

theorem feasible (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (J : Finset I) (hz : ∀ j ∈ J, Named S (z j) 0) (i : I) (d : Z) :
    TestsIn S (fun ω => Bnk.permits a z J i ω d)
      (safeCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c) := by
  have ch (j : I) (hj : j ∈ J) : TestsIn S
      (fun ω => ¬∃ v, Bnk.ask (a i ω) d v ∧ Bnk.fires a z j v ω)
      (banCost (Fintype.card X) (Fintype.card Z) c) := by
    have h := from_table hs ((ha i).product ((ha j).product (hz j hj)))
      (fun p => ¬∃ v, Bnk.ask p.1 d v ∧ Bnk.ask p.2.1 p.2.2 v)
    simpa only [banCost,Fintype.card_prod,fires] using h
  exact (every_on hs J (f:=fun j ω => ¬∃ v, Bnk.ask (a i ω) d v ∧ Bnk.fires a z j v ω)
    ch).weaken (Nat.mul_le_mul_right _ (card_le_univ _))

end Banks

end
end Typical.Circuit

import BatchGates
import SliceQuery
import ExactPorts

/-!
# Verifying all queries in parallel using one clause per physical row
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


def typedCost (inputs rows dirs ports w d h c : ℕ) :=
  scheduleCost inputs rows dirs c +
    (ports*clausePrice w d h (dispatchCost inputs rows dirs c) +
      inputs*(viaCost ports rows dirs c+0+1))

omit [Fintype I] [Fintype Z] in
theorem pull_choices {π : Y → Ω} (B : Finset I) (i : I) (hi : i ∈ B) :
    names (fun y => z i (π y)) ⊆ rebase π (choices z B) := by
  rintro _ ⟨d,rfl⟩
  exact ⟨truth (fun ω => z i ω = d),Set.mem_iUnion.mpr
    ⟨i,Set.mem_iUnion.mpr ⟨hi,⟨d,rfl⟩⟩⟩,rfl⟩

omit [Fintype X] [Fintype Z] in
theorem pull_clear {π : Y → Ω} (h : Bnk.Clear a z univ) :
    Bnk.Clear (fun i y => a i (π y)) (fun j y => z j (π y)) univ :=
  fun i hi j hj v ω => h i hi j hj v (π ω)

omit [Fintype X] [Fintype Z] in
theorem pull_answers {π : Y → Ω} (b : I → Ω → W) (d : W) (f : X → W → Bool)
    (v : V) (y : Y) :
    Bnk.answers (fun i y => a i (π y)) (fun i y => z i (π y)) (fun i y => b i (π y))
      d f v y = Bnk.answers a z b d f v (π y) := rfl

omit [Fintype X] [Fintype Z] in
theorem check_iff (hl : Bnk.Clear a z univ) (b : I → Ω → W) (d : W) (f : X → W → Bool)
    (r : V → Bit Ω) (y : I → Bit Ω) (ω : Ω) :
    ((∀ v, Bnk.answers a z b d f v ω = r v ω) ∧
      ∀ i, Bnk.via a z r i ω = y i ω) ↔
      ((∀ v, Bnk.answers a z b d f v ω = r v ω) ∧
        ∀ i, f (a i ω) (b i ω) = y i ω) := by
  suffices h : ∀ (h : ∀ v, Bnk.answers a z b d f v ω = r v ω) i,
      Bnk.via a z r i ω = f (a i ω) (b i ω) by
    exact ⟨fun ⟨g,he⟩ => ⟨g,fun i => (h g i).symm.trans (he i)⟩,
      fun ⟨g,he⟩ => ⟨g,fun i => (h g i).trans (he i)⟩⟩
  intro h i
  rw [←congrFun (Bnk.decoded hl b d f i) ω]
  simp only [via,h]

variable [Fintype E] [Fintype D] [Fintype W] [Fintype L]

theorem verify_reads (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hz : ∀ i, Named S (z i) 0) (hl : Bnk.Clear a z univ)
    (ρ : E → W → D) (hρ : Injective ρ)
    {b : I → Ω → E × W × L} (d : E × W × L)
    (hb : ∀ i j, Named S (fun ω => ρ (b i ω).1 j) c)
    (hc : ∀ i, Named S (fun ω => (b i ω).2.1) c)
    (hd : ∀ i, Named S (fun ω => (b i ω).2.2) c)
    (f : X → E × W × L → Bool)
    {r : V → Bit Ω} (hr : ∀ v, r v ∈ S) (v : V) :
    Audit S (fun ω => Bnk.answers a z b d f v ω = r v ω)
      (Fintype.card W) (Fintype.card E)
      (clausePrice (Fintype.card W) (Fintype.card D) (Fintype.card L)
        (dispatchCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c)) := by
  exact clause_lookup hs ρ hρ (a:=fun ω => (Bnk.send a z b d v ω).1)
    (j:=fun ω => (Bnk.send a z b d v ω).2.1)
    (z:=fun ω => (Bnk.send a z b d v ω).2.2) (hr v)
    (fun j => Bnk.dispatch hs ha hz hl d v (b:=b) (h:=fun p => ρ p.1 j) (fun i => hb i j))
    (Bnk.dispatch hs ha hz hl d v (b:=b) (h:=fun p => p.2.1) hc)
    (Bnk.dispatch hs ha hz hl d v (b:=b) (h:=fun p => p.2.2) hd)
    (fun e i l => Bnk.write (fun x => f x (e,i,l)) v)

omit [Fintype E] [Fintype D] [Fintype W] [Fintype L] [Fintype I] in
theorem verify_output (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hz : ∀ i, Named S (z i) 0) {r : V → Bit Ω} {y : I → Bit Ω}
    (hr : ∀ v, r v ∈ S) (hy : ∀ i, y i ∈ S) (hw : 1 ≤ w) (i : I) :
    Audit S (fun ω => Bnk.via a z r i ω = y i ω) w 1
      (viaCost (Fintype.card V) (Fintype.card X) (Fintype.card Z) c+0+1) := by
  have h := oper (fun u v => u == v) (Bnk.via_cost hs ha hz hr i) (ready (hy i))
  have he : act (fun u v => u == v) (Bnk.via a z r i) (y i) =
      truth (fun ω => Bnk.via a z r i ω = y i ω) := iff_bit fun _ => by simp [act]
  rw [he] at h
  exact audit_test h hw

end Banks

end
end Typical.Circuit

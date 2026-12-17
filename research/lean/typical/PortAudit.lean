import BatchClauses

/-!
# Separating the private read answers from the external lookup relation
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
variable [Fintype E] [Fintype D] [Fintype W] [Fintype L]

theorem raw (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hz : ∀ i, Named S (z i) 0) (hl : Bnk.Clear a z univ)
    (ρ : E → W → D) (hρ : Injective ρ)
    {b : I → Ω → E × W × L} (d : E × W × L)
    (hb : ∀ i j, Named S (fun ω => ρ (b i ω).1 j) c)
    (hc : ∀ i, Named S (fun ω => (b i ω).2.1) c)
    (hd : ∀ i, Named S (fun ω => (b i ω).2.2) c)
    (f : X → E × W × L → Bool)
    {r : V → Bit Ω} (hr : ∀ v, r v ∈ S) {y : I → Bit Ω} (hy : ∀ i, y i ∈ S)
    (hw : 1 ≤ Fintype.card W) :
    Audit S (fun ω => (∀ v, Bnk.answers a z b d f v ω = r v ω) ∧
      ∀ i, f (a i ω) (b i ω) = y i ω)
      (Fintype.card W) (Fintype.card V * Fintype.card E + Fintype.card I)
      (Fintype.card V * clausePrice (Fintype.card W) (Fintype.card D) (Fintype.card L)
        (dispatchCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) c) +
        Fintype.card I*(viaCost (Fintype.card V) (Fintype.card X) (Fintype.card Z) c+0+1)) := by
  have h₁ := Audit.series (Bnk.verify_reads hs ha hz hl ρ hρ (b:=b) d hb hc hd f hr)
  have h₂ := Audit.series (Bnk.verify_output hs ha hz hr hy hw)
  exact (h₁.conj h₂).mono Set.Subset.rfl (by simp) le_rfl (Bnk.check_iff hl b d f r y)

variable [LinearOrder Z] [Nonempty Z]

include Bnk in
theorem batch_checks (hs : Known S) (ha : ∀ i, Named S (a i) c)
    (hj : Fintype.card I ≤ Fintype.card Z)
    (ρ : E → W → D) (hρ : Injective ρ)
    {b : I → Ω → E × W × L} (d : E × W × L)
    (hb : ∀ i j, Named S (fun ω => ρ (b i ω).1 j) c)
    (hc : ∀ i, Named S (fun ω => (b i ω).2.1) c)
    (hd : ∀ i, Named S (fun ω => (b i ω).2.2) c)
    (f : X → E × W × L → Bool) {y : I → Bit Ω} (hy : ∀ i, y i ∈ S)
    (hw : 1 ≤ Fintype.card W) {π : Y → Ω} (hπ : Surjective π)
    {R : Set (Bit Y)} (hR : rebase π S ⊆ R)
    {r : V → Bit Y} (hr : ∀ v, r v ∈ R) :
    ∃ out : V → Bit Ω, Audit R (fun ω => (∀ v, out v (π ω) = r v ω) ∧
      ∀ i, f (a i (π ω)) (b i (π ω)) = y i (π ω))
      (Fintype.card W) (Fintype.card V * Fintype.card E + Fintype.card I)
      (typedCost (Fintype.card I) (Fintype.card X) (Fintype.card Z) (Fintype.card V)
        (Fintype.card W) (Fintype.card D) (Fintype.card L) c) := by
  obtain ⟨z,hz,h₁⟩ := Bnk.schedule hs ha hj
  let T := R ∪ rebase π (choices z univ)
  have ht : rebase π S ⊆ T := hR.trans Set.subset_union_left
  have hT : Known T := fun b => ht ⟨_,hs b,rfl⟩
  have h₂ := h₁.lift hπ hR
  have h₃ := (given (S:=R) Set.Subset.rfl).both h₂
  rw [zero_add] at h₃
  exact ⟨Bnk.answers a z b d f,(Bnk.raw (a:=fun i ω => a i (π ω))
    (z:=fun i ω => z i (π ω)) hT (fun i => (ha i).lift hπ ht)
    (fun i => named_zero ((pull_choices univ i (mem_univ i)).trans Set.subset_union_right))
    (Bnk.pull_clear hz) ρ hρ (b:=fun i ω => b i (π ω)) d
    (fun i j => (hb i j).lift hπ ht) (fun i => (hc i).lift hπ ht)
    (fun i => (hd i).lift hπ ht) f (r:=r) (fun v => Or.inl (hr v))
    (y:=fun i => feed π (y i)) (fun i => ht ⟨_,hy i,rfl⟩) hw).prepend h₃⟩

end Banks

end
end Typical.Circuit

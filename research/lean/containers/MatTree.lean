import GateResponse

/-!
# Read-once trees with arbitrary finite matroid gates
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

/-- Acceptance means that the flags of the failed children are independent.
The gate labels are local to a single node. The support may have unused vertices. -/
inductive MatTree {V : Type*} [DecidableEq V] :
    (Finset V → Prop) → Finset V → Prop
  | leaf (v : V) : MatTree (fun X => v ∉ X) {v}
  | gate {D : Finset ℕ} {σ : Finset ℕ → Prop} {L : ℕ → Finset V}
      {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {U : Finset V} :
      ExchangeOn σ D → (D : Set ℕ).PairwiseDisjoint L → D.biUnion L ⊆ U →
      (∀ i ∈ D, MatTree (Q i) (L i)) →
      (∀ X, P X ↔ circuitGate D σ Q X) → MatTree P U

theorem MatTree.start (h : MatTree P U) : P ∅ := by
  induction h with
  | leaf => simp
  | @gate D σ L Q P U h _ _ _ he ih =>
    rw [he,circuitGate,show flags D Q ∅ = ∅ from eq_empty_of_forall_notMem fun i hi =>
      (mem_filter.mp hi).2 (ih i (mem_filter.mp hi).1)]
    exact h.empty

theorem MatTree.outside (h : MatTree P U) : Off U P := by
  induction h with
  | leaf v =>
    intro w hw X
    have hn : v ≠ w := Ne.symm (by simpa using hw)
    simp [hn]
  | gate _ _ hu _ he ih =>
    intro v hv X
    simp only [he,circuitGate,flag_out ih v (fun hh => hv (hu hh))]

theorem MatTree.down (h : MatTree P U) (hs : X ⊆ Y) (hy : P Y) : P X := by
  induction h generalizing X Y with
  | leaf => exact fun hv => hy (hs hv)
  | gate h _ _ _ he ih =>
    exact (he X).mpr (circuit_down h (fun i hi _ _ h₁ h₂ => ih i hi h₁ h₂) hs ((he Y).mp hy))

theorem MatTree.response (h : MatTree P U) (ha : 0 ≤ a) (W : Finset V) :
    Response W a P U := by
  induction h with
  | leaf v => exact Response.leaf v W a
  | @gate D σ L Q P U h hd hu hc he ih =>
    have ho : ∀ i ∈ D, Off (L i) (Q i) := fun i hi => (hc i hi).outside
    have hp : ∀ i ∈ D, ∀ {X Y}, X ⊆ Y → Q i Y → Q i X :=
      fun i hi _ _ h₁ h₂ => (hc i hi).down h₁ h₂
    rw [show P = circuitGate D σ Q from funext fun X => propext (he X)]
    exact (Response.gate h hd ho hp ha ih).weaken ha (circuit_down h hp) hu


end
end Flagship.Containers.Routing

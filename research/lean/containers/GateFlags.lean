import ResponseGreedy

/-!
# Activations and the two states of a child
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

def flags (D : Finset ℕ) (Q : ℕ → Finset V → Prop) (X : Finset V) :=
  D.filter fun i => ¬ Q i X

def circuitGate (D : Finset ℕ) (σ : Finset ℕ → Prop) (Q : ℕ → Finset V → Prop)
    (X : Finset V) := σ (flags D Q X)

omit [DecidableEq V] in
theorem flag_subset (D : Finset ℕ) (Q : ℕ → Finset V → Prop) (X : Finset V) :
    flags D Q X ⊆ D := filter_subset _ _

omit [DecidableEq V] in
theorem flag_up (hh : ∀ i ∈ D, ∀ {X Y}, X ⊆ Y → Q i Y → Q i X) :
    Monotone (flags D Q) := fun _ _ hs i hi =>
  let h := mem_filter.mp hi
  mem_filter.mpr ⟨h.1,fun he => h.2 (hh i h.1 hs he)⟩

omit [DecidableEq V] in
theorem circuit_down (h : ExchangeOn σ D)
    (hh : ∀ i ∈ D, ∀ {X Y}, X ⊆ Y → Q i Y → Q i X)
    {X Y : Finset V} (hs : X ⊆ Y) :
    circuitGate D σ Q Y → circuitGate D σ Q X :=
  h.down (flag_up hh hs) (flag_subset _ _ _)

omit [DecidableEq V] in
theorem flag_cases (hi : i ∈ D) (Q : ℕ → Finset V → Prop) (X : Finset V) :
    flags D Q X = if Q i X then flags (D.erase i) Q X
      else insert i (flags (D.erase i) Q X) := by
  ext j
  by_cases he : Q i X <;> by_cases hj : j = i <;> simp [he,hj,flags,hi]

theorem flag_out (hq : ∀ i ∈ D, Off (L i) (Q i)) :
    Only (D.biUnion L) (flags D Q) := by
  intro v hv X
  ext i
  simp only [flags,mem_filter]
  by_cases hi : i ∈ D
  · rw [hq i hi v (fun hm => hv (mem_biUnion.mpr ⟨i,hi,hm⟩))]
  · simp [hi]

theorem single_out (hq : ∀ i ∈ D, Off (L i) (Q i)) (i : ℕ) :
    Only ((D.erase i).biUnion L) (flags (D.erase i) Q) :=
  flag_out fun j hj => hq j (mem_erase.mp hj).2

theorem split_arms (hd : (D : Set ℕ).PairwiseDisjoint L) (hi : i ∈ D) :
    Disjoint ((D.erase i).biUnion L) (L i) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (hd (mem_erase.mp hj).2 hi (mem_erase.mp hj).1) hh hw


end
end Flagship.Containers.Routing

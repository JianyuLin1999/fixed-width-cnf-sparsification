import GateFlags

/-!
# The marginal effect of one input to a matroid gate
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

theorem circuit_channel (h : ExchangeOn σ D) (hd : (D : Set ℕ).PairwiseDisjoint L)
    (hq : ∀ i ∈ D, Off (L i) (Q i)) (hi : i ∈ D) :
    Channel (L i) (Q i) (circuitGate D σ Q) := by
  let R := flags (D.erase i) Q
  let l := fun X => testFn σ (insert i (R X))
  let m := fun X => testFn σ (R X) - l X
  have hr : Only ((D.erase i).biUnion L) R := single_out hq i
  have hh (X) : σ (insert i (R X)) → σ (R X) :=
    h.down (subset_insert i _)
      (insert_subset hi ((flag_subset _ _ _).trans (erase_subset _ _)))
  refine ⟨_,l,m,split_arms hd hi,?_,?_,?_,?_⟩
  · intro v hv X
    simp only [l,hr v hv]
  · intro v hv X
    simp only [m,l,hr v hv]
  · intro X
    by_cases hs : σ (insert i (R X))
    · simp [m,l,testFn,hs,hh X hs]
    · by_cases he : σ (R X) <;> simp [m,l,testFn,hs,he]
  intro X
  by_cases hb : Q i X
  · have he : testFn (circuitGate D σ Q) X = testFn σ (R X) := by
      simp only [testFn,circuitGate,flag_cases hi,if_pos hb,R]
    rw [he,show testFn (Q i) X = 1 from if_pos hb]
    unfold m
    ring
  · have he : testFn (circuitGate D σ Q) X = l X := by
      simp only [testFn,circuitGate,flag_cases hi,if_neg hb,l,R]
    rw [he,show testFn (Q i) X = 0 from if_neg hb,mul_zero,add_zero]

def toggleReject (D : Finset ℕ) (σ : Finset ℕ → Prop) (Q : ℕ → Finset V → Prop)
    (o : ℕ → ℕ) (i : ℕ) (X : Finset V) :=
  i ∈ rejected σ o (insert i (flags (D.erase i) Q X))

theorem toggle_only (hq : ∀ i ∈ D, Off (L i) (Q i)) (i : ℕ)
    (σ : Finset ℕ → Prop) (o : ℕ → ℕ) :
    Only ((D.erase i).biUnion L) (testFn (toggleReject D σ Q o i)) := by
  intro v hv X
  simp only [testFn,toggleReject,single_out hq i v hv]
  congr 1

omit [DecidableEq V] in
theorem toggle_eq (hi : i ∈ D) (σ : Finset ℕ → Prop) (o : ℕ → ℕ)
    (Q : ℕ → Finset V → Prop) (X : Finset V) :
    i ∈ rejected σ o (flags D Q X) ↔ toggleReject D σ Q o i X ∧ ¬Q i X := by
  rw [flag_cases hi]
  by_cases hb : Q i X
  · simp only [hb,if_true,not_true_eq_false,and_false,iff_false]
    intro hh
    exact notMem_erase i D (flag_subset _ _ _ (mem_filter.mp hh).1)
  · simp [hb,toggleReject]


end
end Flagship.Containers.Routing

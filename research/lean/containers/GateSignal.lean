import GateSelect

/-!
# Passing a circuit rejection to its activated child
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

def cascade (D : Finset ℕ) (σ : Finset ℕ → Prop) (Q : ℕ → Finset V → Prop)
    (o : ℕ → ℕ) (J : ℕ → Finset V → Finset V) (X : Finset V) :=
  (rejected σ o (flags D Q X)).biUnion fun i => J i X

theorem cascade_sound (h : ExchangeOn σ D) (hf : Injective o)
    (hd : ∀ i ∈ D, ∀ {X Y}, X ⊆ Y → Q i Y → Q i X)
    (hq : ∀ i ∈ D, Off (L i) (Q i))
    (hJ : ∀ i ∈ D, Designates (Q i) (L i) (J i)) :
    Designates (circuitGate D σ Q) (D.biUnion L) (cascade D σ Q o J) := by
  have hs (X : Finset V) : rejected σ o (flags D Q X) ⊆ D :=
    (filter_subset _ _).trans (flag_subset _ _ _)
  constructor
  · intro X
    exact biUnion_subset_iff_forall_subset.mpr fun i hi => (hJ i (hs X hi)).inside X
  · intro v hv X
    rw [cascade,cascade,flag_out hq v hv]
    exact biUnion_congr rfl fun i hi => (hJ i (hs X hi)).localize v
      (fun h₀ => hv (mem_biUnion.mpr ⟨i,hs X hi,h₀⟩)) X
  · intro X Y hxy v hv
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hv
    have ht := struck_mono (mem_filter.mp hi).2 (flag_up hd hxy)
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨ht.1,ht⟩,(hJ i (hs X hi)).up hxy hu⟩
  intro X
  constructor
  · intro he
    by_contra hn
    obtain ⟨i,hi⟩ := edge_witness h hf (X:=flags D Q X) hn
    obtain ⟨hm,hn⟩ := mem_filter.mp hi.1
    have hv := mt ((hJ i hm).exactness X).mp hn
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hv
    have ht : v ∈ cascade D σ Q o J X :=
      mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi.1,hi⟩,hv⟩
    rw [he] at ht
    exact notMem_empty _ ht
  · intro he
    refine eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp hv
    obtain ⟨hi,Y,hy,_,hn,_⟩ := (mem_filter.mp hi).2
    exact hn (h.down (insert_subset hi hy) (flag_subset D Q X) he)

omit [DecidableEq V] in
theorem sum_declines (D : Finset ℕ) (Q : ℕ → Finset V → Prop)
    (w : ℕ → ℝ) (X : Finset V) :
    ∑ i ∈ flags D Q X, w i = ∑ i ∈ D, blockPrice (Q i) (w i) X := by
  rw [flags,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases hh : Q i X <;> simp [blockPrice,hh]


end
end Flagship.Containers.Routing

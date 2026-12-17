import GateConsequences

/-!
# Uniform matroids and the two elementary Boolean gates
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

omit [DecidableEq V] in
theorem quota_exchange (D : Finset ℕ) (k : ℕ) :
    ExchangeOn (fun X => X.card ≤ k) D := by
  refine ⟨Nat.zero_le _,fun h _ hx => (card_le_card h).trans hx,?_⟩
  intro X Y _ _ _ h hn
  obtain ⟨i,hi,hn'⟩ := not_subset.mp (show ¬ Y ⊆ X from fun hh => hn.not_ge (card_le_card hh))
  exact ⟨i,hi,hn',by rw [card_insert_of_notMem hn']; omega⟩

private theorem gate_two
    (hp : MatTree P U) (hq : MatTree Q T) (hd : Disjoint U T)
    (k : ℕ) :
    MatTree (fun X => (if P X then 0 else 1) + (if Q X then 0 else 1) ≤ k) (U ∪ T) := by
  let L : ℕ → Finset V := fun i => if i = 0 then U else T
  let J : ℕ → Finset V → Prop := fun i => if i = 0 then P else Q
  refine MatTree.gate (L:=L) (Q:=J) (quota_exchange {0,1} k) ?_ ?_ ?_ ?_
  · intro i hi j hj hn
    change Disjoint (L i) (L j)
    simp at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [L,hd,hd.symm] at hn ⊢
  · simp [L]
  · intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [J,L,hp,hq]
  intro X
  by_cases he : P X <;> by_cases ht : Q X <;>
    simp [circuitGate,flags,J,filter_insert,filter_singleton,he,ht]

theorem ReadTree.mat (h : ReadTree P U r) : MatTree P U := by
  induction h with
  | leaf v => exact MatTree.leaf v
  | @both P Q U T r s _ _ hd ih jh =>
    have he : (fun X => P X ∧ Q X) =
        fun X => (if P X then 0 else 1) + (if Q X then 0 else 1) ≤ (0:ℕ) := by
      funext X
      by_cases h : P X <;> by_cases h' : Q X <;> simp [h,h']
    rw [he]
    exact gate_two ih jh hd 0
  | @any P Q U T r s _ _ hd ih jh =>
    have he : (fun X => P X ∨ Q X) =
        fun X => (if P X then 0 else 1) + (if Q X then 0 else 1) ≤ (1:ℕ) := by
      funext X
      by_cases h : P X <;> by_cases h' : Q X <;> simp [h,h']
    rw [he]
    exact gate_two ih jh hd 1


end
end Flagship.Containers.Routing

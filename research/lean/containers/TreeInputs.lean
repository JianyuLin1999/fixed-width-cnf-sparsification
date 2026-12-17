import GateIndependence

/-!
# Independent sets described by a formula with distinct input variables
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

/-- P means acceptance. A gate fails when at least one input fails at 'both',
and when the two inputs both fail at 'any'. -/
inductive ReadTree {V : Type*} [DecidableEq V] :
    (Finset V → Prop) → Finset V → ℕ → Prop
  | leaf (v : V) : ReadTree (fun X => v ∉ X) {v} 1
  | both {P Q : Finset V → Prop} {U T : Finset V} {r s : ℕ} : ReadTree P U r → ReadTree Q T s → Disjoint U T →
      ReadTree (fun X => P X ∧ Q X) (U ∪ T) (max r s)
  | any {P Q : Finset V → Prop} {U T : Finset V} {r s : ℕ} : ReadTree P U r → ReadTree Q T s → Disjoint U T →
      ReadTree (fun X => P X ∨ Q X) (U ∪ T) (r+s)

theorem ReadTree.bound (h : ReadTree P U r) : 0 < r := by
  induction h with
  | leaf => exact Nat.one_pos
  | both _ _ _ ih jh => omega
  | any _ _ _ ih jh => omega

theorem ReadTree.outside (h : ReadTree P U r) : Off U P := by
  induction h with
  | leaf v =>
    intro w hw X
    have hn : v ≠ w := Ne.symm (by simpa using hw)
    simp [hn]
  | both _ _ _ ih jh =>
    intro v hv X
    simp only [mem_union,not_or] at hv
    simp only [ih v hv.1,jh v hv.2]
  | any _ _ _ ih jh =>
    intro v hv X
    simp only [mem_union,not_or] at hv
    simp only [ih v hv.1,jh v hv.2]

theorem ReadTree.down (h : ReadTree P U r) (hY : P Y) (hx : X ⊆ Y) : P X := by
  induction h with
  | leaf => exact fun h => hY (hx h)
  | both _ _ _ ih jh => exact ⟨ih hY.1,jh hY.2⟩
  | any _ _ _ ih jh => exact hY.imp ih jh

theorem ReadTree.start (h : ReadTree P U r) : P ∅ := by
  induction h with
  | leaf => simp
  | both _ _ _ ih jh => exact ⟨ih,jh⟩
  | any _ _ _ ih _ => exact .inl ih

def TreePrice (P : Finset V → Prop) (U W : Finset V) (r : ℕ) (q a : ℝ) : Prop :=
  ∃ G, Based G U ∧ (∀ X ⊆ W, Legal G X → P X) ∧
    accept W a P ≤ Real.exp (-(rateCurve r (a/q) * bill q G))



end
end Flagship.Containers.Routing

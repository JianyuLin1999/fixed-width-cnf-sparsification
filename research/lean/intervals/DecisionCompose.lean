import DecisionLength

/-!
# Composing interval decoders without recording a list of fingerprints

A stage may choose its next test from the complete preceding output.
The charge is the drop in one potential of the current container.
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}

variable {P : Finset V → Prop} {cost : Finset V → ℝ}
variable {Q R : Finset V → Finset V → Prop}

def Partition (P : Finset V → Prop) (cost : Finset V → ℝ)
    (Q : Finset V → Finset V → Prop) (S W : Finset V) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, P I → S ⊆ I → I ⊆ W →
    S ⊆ f I ∧ f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧
    (∀ J, P J → f I ⊆ J → J ⊆ g (f I) → f J = f I) ∧
    (f I).card + cost (g (f I)) ≤ (S.card:ℝ) + cost W ∧ Q (f I) (g (f I))

omit [DecidableEq V] in
theorem stop (h : Q S W) : Partition P cost Q S W :=
  ⟨fun _ => S,fun _ => W,fun _ _ hs hw =>
    ⟨Subset.rfl,hs,hw,Subset.rfl,fun _ _ _ _ => rfl,le_rfl,h⟩⟩

omit [DecidableEq V] in
theorem compose (hp : ∀ I J, P I → J ⊆ I → P J)
    (h : Partition P cost Q S W)
    (next : ∀ T C, P T → T ⊆ C → C ⊆ W → Q T C → Partition P cost R T C) :
    Partition P cost R S W := by
  obtain ⟨f,g,h⟩ := h
  have aux : ∀ T, ∃ a b : Finset V → Finset V,
      P T → T ⊆ g T → g T ⊆ W → Q T (g T) → ∀ I, P I → T ⊆ I → I ⊆ g T →
      T ⊆ a I ∧ a I ⊆ I ∧ I ⊆ b (a I) ∧ b (a I) ⊆ g T ∧
      (∀ J, P J → a I ⊆ J → J ⊆ b (a I) → a J = a I) ∧
      (a I).card + cost (b (a I)) ≤ (T.card:ℝ) + cost (g T) ∧ R (a I) (b (a I)) := by
    intro T
    by_cases ok : P T ∧ T ⊆ g T ∧ g T ⊆ W ∧ Q T (g T)
    · obtain ⟨a,b,hab⟩ := next T (g T) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
      exact ⟨a,b,fun _ _ _ _ => hab⟩
    exact ⟨id,id,fun ht hs hw hq => False.elim (ok ⟨ht,hs,hw,hq⟩)⟩
  choose a b hab using aux
  refine ⟨fun I => a (f I) I,fun T => b (f T) T,fun I hi hs hw => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h I hi hs hw
  obtain ⟨j₁,j₂,j₃,j₄,j₅,j₆,j₇⟩ :=
    hab (f I) (hp _ _ hi h₂) (h₂.trans h₃) h₄ h₇ I hi h₂ h₃
  dsimp only
  rw [h₅ _ (hp _ _ hi j₂) j₁ (j₂.trans h₃)]
  refine ⟨h₁.trans j₁,j₂,j₃,j₄.trans h₄,?_,j₆.trans h₆,j₇⟩
  intro J hj ht hc
  rw [h₅ _ hj (j₁.trans ht) (hc.trans j₄)]
  exact j₅ _ hj ht hc

omit [DecidableEq V] in
theorem iterate (hp : ∀ I J, P I → J ⊆ I → P J) (hs : P S) (hw : S ⊆ W)
    (step : ∀ T C, P T → T ⊆ C → C ⊆ W → ¬ Q T C →
      Partition P cost (fun _ B => B ⊂ C) T C) :
    Partition P cost Q S W := by
  induction W using Finset.strongInductionOn generalizing S with
  | _ W ih =>
    by_cases h : Q S W
    · exact stop h
    apply compose hp (step S W hs hw Subset.rfl h)
    intro T C ht hc _ hlt
    exact ih C hlt ht hc fun U B hu hb hB => step U B hu hb (hB.trans hlt.1)

end Decision
end
end Flagship.Containers.Routing

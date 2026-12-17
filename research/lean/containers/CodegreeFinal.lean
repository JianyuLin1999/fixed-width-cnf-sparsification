import Cheap

/-! Unconditional weighted codegree consequences with both tradeoffs.
The maps can be chosen before the independent set is given. -/
open Finset
namespace Flagship.Containers
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem codegree_17 (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ C : Finset V → Finset V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ C S ∧
      (∑ E ∈ H with E ⊆ C S, w E) ≤ 17/64 * (∑ E ∈ H, w E) ∧
      ((C S).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * ((S.card : ℝ) - q * Fintype.card V) / (2^9*17*q)) :=
  weighted_codegree_strong (cheap V) H w hH hw he hd hq hq' hdeg

theorem codegree_19_4 (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ C : Finset V → Finset V, ∀ I, Legal H I → ∃ S, S ⊆ I ∧ I ⊆ C S ∧
      (∑ E ∈ H with E ⊆ C S, w E) ≤ 1/2 * (∑ E ∈ H, w E) ∧
      ((C S).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * ((S.card : ℝ) - q * Fintype.card V) / (2^9*(19/4)*q)) :=
  weighted_codegree_sharp (sharp V) H w hH hw he hd hq hq' hdeg

theorem maps_19_4 (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < δ/(2^9*(19/4)))
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ S C : Finset V → Finset V, ∀ I, Legal H I → S I ⊆ I ∧ I ⊆ C (S I) ∧
      ((C (S I)).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * (((S I).card : ℝ) - q * Fintype.card V) / (2^9*(19/4)*q)) :=
  weighted_codegree_sharp_maps (sharp V) H w hH hw he hd hq hq' hdeg

end Flagship.Containers

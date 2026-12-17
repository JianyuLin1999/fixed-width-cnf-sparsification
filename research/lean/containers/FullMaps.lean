import CodegreeFinal

/-!
# Both maps in the weighted codegree corollary

The two tradeoffs allow separate choices of the fingerprint and container
maps. Within each tradeoff the same maps simultaneously give the induced
mass and cardinality estimates for every independent set.
-/

namespace Flagship.Containers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The smaller fingerprint coefficient, with induced mass at most one half. -/
theorem full_maps_19_4 (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ S C : Finset V → Finset V, ∀ I, Legal H I → S I ⊆ I ∧ I ⊆ C (S I) ∧
      (∑ E ∈ H with E ⊆ C (S I), w E) ≤ 1/2 * (∑ E ∈ H, w E) ∧
      ((C (S I)).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * (((S I).card : ℝ) - q * Fintype.card V) / (2^9*(19/4)*q)) := by
  obtain ⟨C,hC⟩ := codegree_19_4 H w hH hw he hd hq hq' hdeg
  choose! S hS using hC
  exact ⟨S,C,hS⟩

/-- The smaller induced mass, at most 17/64 of the original mass. -/
theorem full_maps_17 (H : Graph V) (w : Finset V → ℝ)
    {q δ : ℝ} (hH : ∀ E ∈ H, E.Nonempty) (hw : ∀ E ∈ H, 0 ≤ w E)
    (he : 0 < ∑ E ∈ H, w E) (hd : 0 < δ) (hq : 0 < q) (hq' : q < 1/256)
    (hdeg : ∀ A : Finset V, A.Nonempty → codegree H w A ≤
      δ⁻¹ * q^(A.card - 1) * (∑ E ∈ H, w E) / Fintype.card V) :
    ∃ S C : Finset V → Finset V, ∀ I, Legal H I → S I ⊆ I ∧ I ⊆ C (S I) ∧
      (∑ E ∈ H with E ⊆ C (S I), w E) ≤ 17/64 * (∑ E ∈ H, w E) ∧
      ((C (S I)).card : ℝ) ≤ (Fintype.card V : ℝ) - max (δ * Fintype.card V / 2)
        (δ * (((S I).card : ℝ) - q * Fintype.card V) / (2^9*17*q)) := by
  obtain ⟨C,hC⟩ := codegree_17 H w hH hw he hd hq hq' hdeg
  choose! S hS using hC
  exact ⟨S,C,hS⟩

end Flagship.Containers

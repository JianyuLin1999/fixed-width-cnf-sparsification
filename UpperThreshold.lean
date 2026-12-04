import SparsificationLemma.Cal.Facts
import SparsificationLemma.Cal.Beta
import SparsificationLemma.One
import SparsificationLemma.Side

/-! Fixed-width occurrence cost and exact union for the Calabro branching tree.
The path exponent and the occurrence estimate are for the very same outputs.
No cubic relaxation of the threshold parameter is used. -/
namespace ExactWidth.Upper
open Groundwork.Sparsify SparsificationLemma SparsificationLemma.Cal

/-- Number of clauses in which a variable may occur in one output, counting
both signs and all unit side clauses. This also bounds each signed literal. -/
def cap (k α : ℕ) : ℕ := 2 * (2 + 4 * α * (32 * α) ^ (k - 2)) + 2

/-- The factor from the sum of all retained thresholds has degree exactly
k−1 in α, including at k=2. -/
theorem cap_identity (k α : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ α) :
    8 * cap k α = 48 + 2 * (32 * α) ^ (k - 1) := by
  have h := (stDegSum α k ha hk).2.2
  unfold cap
  omega

/-- An explicit list of same-variable outputs, with disjoint semantics,
the sharp occurrence estimate before rounding, and the entropy leaf bound.
Empty input clauses are excluded by the upstream IsKCNF convention. -/
theorem upstream_tree (k n α : ℕ) (φ : PFml) (hk : 2 ≤ k) (ha : 1 ≤ α)
    (hφ : IsKCNF k n φ) :
    ∃ fs : List PFml, (∀ G ∈ fs, IsKCNF k n G ∧ G.Nodup) ∧
      (fs.length : ℝ) ≤ (2 : ℝ) ^ (yC k α * n) ∧
      (∀ b, ExactlyOne b φ fs) ∧ ∀ G ∈ fs, ∀ v, occN G v ≤ cap k α := by
  let θ := thetaC α
  let D := depthC α k n
  obtain ⟨sat, ok, _⟩ := stNoTaut φ
  have cleaned := ok k n hφ
  have leaf := (gen ha (by omega : 1 ≤ k) cleaned).2.2.1
  refine ⟨outputs θ k D (noTaut φ), ?_, ?_, ?_, ?_⟩
  · intro G hG
    exact ⟨(leaf G hG).1, stNodup θ k D (noTaut φ) G hG⟩
  · simpa only [outputs, List.length_map, θ, D] using
      factIIIy α k n (noTaut φ) ha hk cleaned
  · intro b
    obtain ⟨on, off⟩ := stExactlyOne θ k D (noTaut φ) b
    exact ⟨fun h => on ((sat b).2 h), fun h => off (fun g => h ((sat b).1 g))⟩
  · intro G hG v
    have h := (leaf G hG).2 v
    have d := (stDegSum α k ha hk).2.1
    unfold cap
    omega
end ExactWidth.Upper

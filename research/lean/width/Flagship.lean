import Construction

/-!
# Exact same-variable sparsification has no width-independent base

These endpoints have no assumptions about auxiliary geometric objects or
the existence of a hard distribution. The field, layout and tests are
constructed in Construction.lean.
-/
open Filter
namespace Flagship
open Rate

/-- One fixed positive input block, replicated arbitrarily often. The law
is independent of the sound piece to which the estimate is applied. -/
theorem hard_block (k : ℕ) (hk : 2000 ≤ k) :
    ∃ H : CNF (height k), positiveInput k H ∧
      ∀ m : ℕ, 0 < m → ∃ μ : Law (size k m),
        OnePiece (1/512000) k m (copies k m H) μ := by
  obtain ⟨b⟩ := Construction.block_exists k hk
  exact ⟨b.H, b.input, fun m hm => b.onePiece hk hm⟩

theorem theorem_one : TheoremOne (1/512000) := by
  filter_upwards [eventually_ge_atTop 2000] with k hk
  exact hard_block k hk

/-- Even partial coverage of a fixed positive mass forces a large piece. -/
theorem partial_obstruction (k : ℕ) (hk : 2000 ≤ k) :
    ∃ H : CNF (height k), positiveInput k H ∧
      ∀ (P : ℕ → ℝ), PolyBound P → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∃ μ : Law (size k m),
        OnePiece (1/512000) k m (copies k m H) μ ∧
        ∀ {M : ℕ} {G : Fin M → CNF (size k m)},
        (∀ i, width k (G i)) → (∀ i, sol (G i) ⊆ sol (copies k m H)) →
        (M : ℝ) ≤ P (size k m) * (2 : ℝ)^(epsilon (1/512000) k * size k m) →
        δ ≤ μ.mass (covered G) → ∃ i, Large (1/512000) k m (G i) := by
  obtain ⟨H,hH,h⟩ := hard_block k hk
  refine ⟨H,hH,?_⟩
  intro P hP δ hδ
  filter_upwards [corollary_two (by norm_num : (0:ℝ) < 1/512000)
    (by omega : 0 < k) hP hδ, eventually_gt_atTop 0] with m hm hm'
  obtain ⟨μ,hμ⟩ := h m hm'
  exact ⟨μ,hμ,hm hμ⟩

/-- Quantified exact-cover lower bound. The same piece has the charged
clause count, total size and occurrence lower bounds. -/
theorem exact_obstruction (k : ℕ) (hk : 2000 ≤ k) :
    ∃ H : CNF (height k), positiveInput k H ∧
      ∀ P : ℕ → ℝ, PolyBound P → ∀ᶠ m : ℕ in atTop,
      ∀ {M : ℕ} {G : Fin M → CNF (size k m)},
        (∀ i, width k (G i)) → covered G = sol (copies k m H) →
        (M : ℝ) ≤ P (size k m) * (2 : ℝ)^(epsilon (1/512000) k * size k m) →
        ∃ i, Large (1/512000) k m (G i) := by
  obtain ⟨H,hH,h⟩ := hard_block k hk
  refine ⟨H,hH,?_⟩
  intro P hP
  filter_upwards [exact_cover (by norm_num : (0:ℝ) < 1/512000)
    (by omega : 0 < k) hP, eventually_gt_atTop 0] with m hm hm'
  obtain ⟨μ,hμ⟩ := h m hm'
  exact hm hμ

/-- Excludes an absolute base on a common positive interval of rates. -/
theorem no_uniform_base : ¬ Rate.UniformBase :=
  Rate.no_uniform_base (by norm_num : (0:ℝ) < 1/512000) theorem_one
end Flagship

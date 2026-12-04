import UpperThreshold
import UpperRate
import KSampleOptimum

/-! The occurrence cap retains the logarithm and the degree k−1.
One value of the branching parameter controls both cost and output count. -/
namespace ExactWidth.Upper
open SparsificationLemma

theorem cap_le_power (k α : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ α) :
    cap k α ≤ (32*α)^(k-1) := by
  have hp : 32*α ≤ (32*α)^(k-1) := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by omega : 0<32*α) (by omega : 1≤k-1)
  have h := cap_identity k α hk ha
  omega

theorem simultaneous_cost (k : ℕ) (hk : 2 ≤ k) :
    ∃ b δ : ℝ, 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      ∃ α : ℕ, 1≤α ∧ Cal.yC k α≤ε ∧
        (cap k α : ℝ) ≤ b*Optimum.profile k ε := by
  obtain ⟨B,δ,bp,dp,choice⟩ := choose_alpha k hk
  refine ⟨B^(k-1),δ,pow_pos bp _,dp,?_⟩
  intro ε ep ed
  obtain ⟨α,ha,_,rate,cost⟩ := choice ε ep ed
  refine ⟨α,ha,rate,?_⟩
  calc
    (cap k α : ℝ) ≤ (32*(α:ℝ))^(k-1) := by exact_mod_cast (cap_le_power k α hk ha)
    _ ≤ (B * (Real.log (1/ε) / ε))^(k-1) := pow_le_pow_left₀ (by positivity) cost _
    _ = B^(k-1) * Optimum.profile k ε := by rw [mul_pow]; rfl
end ExactWidth.Upper

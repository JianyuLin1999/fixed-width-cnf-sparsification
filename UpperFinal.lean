import UpperCost
import UpperBridge
import KConclusions

/-! The Calabro occurrence bound and the two-sided density theorem
on the old exact-cover definition, with no sparsification hypothesis. -/
namespace ExactWidth.Upper
open Phase3.DensityRate SparsificationLemma

/-- A fixed width and any sufficiently small real exponent admit a cap on
occurrences of each signed literal in an exact cover on the original variables. -/
theorem occurrence_upper (k : ℕ) (hk : 2≤k) :
    ∃ b δ : ℝ, 0<b ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      ∃ D : ℕ, OccurrenceSparsifiesAt k D ε ∧ (D:ℝ)≤b*Optimum.profile k ε := by
  obtain ⟨b,δ,bp,dp,tune⟩ := simultaneous_cost k hk
  refine ⟨b,δ,bp,dp,?_⟩
  intro ε ep es
  obtain ⟨α,ha,rate,cost⟩ := tune ε ep es
  refine ⟨cap k α,occurrence_of_outputs k (cap k α) ε ?_,cost⟩
  intro n φ hφ
  obtain ⟨fs,well,size,sound,freq⟩ := upstream_tree k n α φ hk ha hφ
  refine ⟨fs,fun G hG => (well G hG).1,size.trans ?_,sound,freq⟩
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n))

/-- The optimal total clause density in the same-variable exact-cover model.
Only k and its lower bound are parameters; both sides are proved. -/
theorem density_tight (k : ℕ) (hk : 2≤k) :
    ∃ l r δ : ℝ, 0<l ∧ 0<r ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
       l*Optimum.profile k ε ≤ Optimum.density k ε ∧
       Optimum.density k ε ≤ r*Optimum.profile k ε :=
  Hard.tight_if_occurrence_upper k hk (occurrence_upper k hk)

/-- The exact base-two expression used in the manuscript. -/
theorem density_tight_log2 (k : ℕ) (hk : 2≤k) :
    ∃ l r δ : ℝ, 0<l ∧ 0<r ∧ 0<δ ∧ ∀ ε : ℝ, 0<ε → ε≤δ →
      l * (Real.logb 2 (1/ε)/ε)^(k-1) ≤ Optimum.density k ε ∧
      Optimum.density k ε ≤ r * (Real.logb 2 (1/ε)/ε)^(k-1) := by
  obtain ⟨l,r,δ,lp,rp,dp,bound⟩ := density_tight k hk
  have p : 0 < (Real.log 2)^(k-1) := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨l * _,r * _,δ,mul_pos lp p,mul_pos rp p,dp,?_⟩
  intro ε ep es
  simpa only [Optimum.profile_base_two,mul_assoc] using bound ε ep es
end ExactWidth.Upper

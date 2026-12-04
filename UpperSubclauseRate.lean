import UpperRate
import UpperSubclause

/-! The same integer parameter simultaneously preserves every subclause-degree
exponent in Calabro's estimate. The multiplicative constant is uniform in
the subclause width h, with the enclosing width k fixed. -/

namespace ExactWidth.Upper
open SparsificationLemma

theorem choose_all_powers (k : ℕ) (hk : 2 ≤ k) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ α : ℕ, 1 ≤ α ∧ k^2 ≤ α ∧ Cal.yC k α ≤ ε ∧
        ∀ h : ℕ, ((32*α)^(k-h) : ℕ) ≤
          b * (Real.log (1/ε)/ε)^(k-h) := by
  obtain ⟨B,δ,bp,dp,choice⟩ := choose_alpha k hk
  let b := (max 1 B)^k
  have base : 1 ≤ max 1 B := le_max_left _ _
  have B1 : B ≤ max 1 B := le_max_right _ _
  have pp : 0 < b := pow_pos (by positivity) _
  refine ⟨b,δ,pp,dp,?_⟩
  intro ε hp he
  obtain ⟨α,ap,ak,rate,cost⟩ := choice ε hp he
  have non : 0 ≤ Real.log (1/ε)/ε := by
    by_contra! neg
    have c : B * (Real.log (1/ε)/ε) < 0 := mul_neg_of_pos_of_neg bp neg
    nlinarith only [cost,c,Nat.cast_nonneg (α:=ℝ) α]
  refine ⟨α,ap,ak,rate,?_⟩
  intro h
  calc
    (((32*α)^(k-h) : ℕ):ℝ) = (32*(α:ℝ))^(k-h) := by push_cast; rfl
    _ ≤ (B*(Real.log (1/ε)/ε))^(k-h) := pow_le_pow_left₀ (by positivity) cost _
    _ = B^(k-h) * (Real.log (1/ε)/ε)^(k-h) := mul_pow ..
    _ ≤ b * (Real.log (1/ε)/ε)^(k-h) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg non _)
      exact (pow_le_pow_left₀ bp.le B1 _).trans (pow_le_pow_right₀ base (Nat.sub_le ..))

open Groundwork.Sparsify SparsificationLemma.Cal

/-- The fixed-width form of equation (5.4) on a single exact decomposition.
One choice of integer parameter handles all inputs, all leaves, and all
nonempty subclauses. A subclause of size h costs power k-h. -/
theorem eq54 (k : ℕ) (hk : 2 ≤ k) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ α : ℕ, 1 ≤ α ∧ ∀ n (φ : PFml), IsKCNF k n φ →
        let fs := outputs (thetaC α) k (depthC α k n) (noTaut φ)
        (fs.length : ℝ) ≤ (2:ℝ)^(ε*n) ∧ (∀ a, ExactlyOne a φ fs) ∧
        ∀ G ∈ fs, ∀ H : Finset PLit, H.Nonempty → H.card ≤ k →
          (frequency G H : ℝ) ≤ B*(Real.log (1/ε)/ε)^(k-H.card) := by
  obtain ⟨b,δ,bp,dp,choice⟩ := choose_all_powers k hk
  refine ⟨3*b,δ,by positivity,dp,?_⟩
  intro ε hp he
  obtain ⟨α,ha,_,rate,powers⟩ := choice ε hp he
  refine ⟨α,ha,?_⟩
  intro n φ hf
  obtain ⟨sat, ok, _⟩ := stNoTaut φ
  refine ⟨?_,?_,?_⟩
  · simp only [outputs, List.length_map]
    apply (factIIIy α k n (noTaut φ) ha hk (ok k n hf)).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n))
  · intro a
    obtain ⟨on, off⟩ := stExactlyOne (thetaC α) k (depthC α k n) (noTaut φ) a
    exact ⟨fun h => on ((sat a).2 h), fun h => off (fun m => h ((sat a).1 m))⟩
  · intro G hG H hn hw
    have freq := subclause_bound k n α φ hk ha hf G hG H hn hw
    have pos : 0 < (32*α)^(k-H.card) := pow_pos (by omega) _
    have t : frequency G H ≤ 3*((32*α)^(k-H.card)) := by omega
    calc
      _ ≤ 3*((((32*α)^(k-H.card)):ℕ):ℝ) := by exact_mod_cast t
      _ ≤ 3*(b*(Real.log (1/ε)/ε)^(k-H.card)) :=
        mul_le_mul_of_nonneg_left (powers H.card) (by norm_num)
      _ = _ := by ring

end ExactWidth.Upper

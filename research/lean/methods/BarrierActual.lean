import BarrierWitness

/-!
# Avoidance itself satisfies a stronger bound on the examples
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

omit [DecidableEq V] in
theorem short_tail (hp : 0 < p) (hu : p ≤ 1)
    (hk : 64*(k:ℝ) ≤ W.card*p) :
    trunc W k (odds p) / (Real.exp p)^W.card ≤ Real.exp (-(W.card*p)/2) := by
  have h₁ : 1 ≤ Real.exp 4 := Real.one_le_exp_iff.mpr (by norm_num)
  have h₂ : 12 ≤ Real.exp 4 := by
    rw [show (4:ℝ)=(4:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (12:ℝ) ≤ (2:ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4)
  have h₃ : odds p / Real.exp 4 ≤ p/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [small_odds hp.le hu]
  apply le_trans (div_le_div_of_nonneg_right
    (trunc_bound (odds_nonneg hp.le) h₁ W k) (by positivity))
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,←Real.exp_sub,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) W.card),
    Nat.cast_nonneg (α:=ℝ) k]

theorem avoidance (g : Scale W D k s p t a z) (hz : 4 ≤ z) :
    coin (W ∪ D) p (okay (family W D k s)) ≤ Real.exp (-(W.card*p)/2) := by
  have hm : Antitone (okay (family W D k s)) := by
    intro X Y h
    by_cases hy : Legal (family W D k s) Y
    · simp [okay,hy,hy.mono h]
    · simp only [okay,if_neg hy];split <;> norm_num
  apply (compare_coin g.hp.le g.unit _ hm).trans
  have hc : law (W ∪ D) p (okay (family W D k s)) ≤
      Sprinkle.Z (W.powersetCard (k+1)) (W ∪ D) p ∅ := by
    rw [start]
    apply law_mono g.hp.le
    intro X _
    by_cases hl : Legal (family W D k s) X
    · have hx : Legal (W.powersetCard (k+1)) X :=
        level_legal.mpr (Nat.lt_succ_of_le (clear.mp hl).1.le)
      simp [okay,hl,hx]
    simp only [okay,if_neg hl];split <;> norm_num
  rw [below_level g.sep] at hc
  apply hc.trans (short_tail g.hp g.unit _)
  have h : (16:ℝ) ≤ z^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right g.slack (Nat.cast_nonneg (α:=ℝ) W.card),g.size]

end
end Flagship.Containers.Routing.RatioBound.Barrier

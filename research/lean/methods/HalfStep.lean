import HalfCost

/-!
# Reduction to a single restriction at probability one half
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


def ticket (K x : ℝ) := x * (1 + Real.sqrt (K*x))

/-- A hypothesis on the expected optimum of induced instances. -/
def Step (V : Type*) [DecidableEq V] (r : ℕ) (K : ℝ) : Prop :=
  ∀ (W : Finset V) (H : Graph V), ranked H W r → ∀ x : ℝ,
    0 < x → 128 * K * x ≤ 1 →
    τ (ticket K x) H ≤ law W (Real.log 2) fun X =>
      τ (ticket K (2*x)) (induced H X)

theorem chance_log : chance (Real.log 2) = 1/2 := by
  rw [chance,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem intensity (hs : 0 < s) (hu : s < 1) :
    ∃ a, 0 < a ∧ chance a = s := by
  refine ⟨-Real.log (1-s),neg_pos.mpr (Real.log_neg (by linarith) (by linarith)),?_⟩
  rw [chance,neg_neg,Real.exp_log (by linarith)]
  ring

theorem iterate (h : Step V r K) (hK : 0 < K) (hr : ranked H W r)
    (hq : 0 < q) (hc : chance a = (1/2:ℝ)^(m+1))
    (hb : 64 * K * (2^(m+1)*q) ≤ 1) :
    τ (ticket K q) H ≤
      law W a fun Y => τ (ticket K (2^(m+1)*q)) (induced H Y) := by
  have h₀ : 128 * K * q ≤ 1 := by
    have h₁ : (2:ℝ) ≤ 2^(m+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ K*q by positivity)]
  induction m generalizing H W q a with
  | zero =>
    rw [show a = Real.log 2 from by
      apply neg_injective
      apply Real.exp_injective
      have h' := chance_log
      unfold chance at hc h'
      norm_num at hc
      linarith]
    simpa using h W H hr q hq h₀
  | succ m ih =>
    obtain ⟨b,hb₀,hb'⟩ := intensity (by positivity : 0 < (1/2:ℝ)^(m+1))
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have ht : chance a = chance (Real.log 2) * chance b := by
      rw [chance_log,hb',hc,pow_succ _ (m+1),mul_comm]
    have he : (2:ℝ)^(m+1)*(2*q) = 2^(m+1+1)*q := by rw [pow_succ _ (m+1)];ring
    have hn : 128 * K * (2*q) ≤ 1 := by
      have h₁ : (4:ℝ) ≤ 2^(m+1+1) := by
        rw [pow_succ, pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=m)]
      nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ K*q by positivity)]
    rw [←law_thin ht]
    refine (h W H hr q hq h₀).trans (law_mono (Real.log_nonneg (by norm_num)) fun X _ => ?_)
    have hX := ih (rank_inside hr X) (show (0:ℝ) < 2*q by positivity) hb' (by rw [he];exact hb) hn
    rw [he] at hX
    refine hX.trans_eq (law_congr (fun Y hy => ?_) b)
    rw [inside_inside H hy]

end
end Flagship.Containers.Routing.Half

import PivotKahn

/-!
# Slacking the clique coupling without losing the leading constant
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def firstRate (n Δ : ℕ) (ε : ℝ) := (1+ε/2)*critical n Δ

theorem couple_rates (hΔ : 2 ≤ Δ) (he : 0 < ε) (hy : 0 < y) (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ firstRate n Δ ε ∧ firstRate n Δ ε ≤ 1 ∧
      firstRate n Δ ε ≤ (n:ℝ)^(-exponent (Δ+1) + y) ∧
      0 ≤ logMargin n Δ (ε/4) ∧ logMargin n Δ (ε/4) ≤ 1 ∧
      logMargin n Δ (ε/4) ≤ (1 - rate n z) * firstRate n Δ ε ^ ((Δ+1).choose 2) := by
  have hx : 0 < exponent (Δ+1) := by unfold exponent;positivity
  have ht := (rate_vanish hz).mul_const (1+ε/2)
  rw [zero_mul] at ht
  filter_upwards [eventually_gt_atTop (0:ℕ),root_upper hΔ hy (by positivity : 0 ≤ 1+ε/2),
    root_upper hΔ hx (by positivity : 0 ≤ 1+ε/2),
    ht.eventually_le_const (by positivity : 0 < ε/4)] with n hn h₁ h₂ h₃
  rw [neg_add_cancel,Real.rpow_zero] at h₂
  have hp : 0 ≤ firstRate n Δ ε := mul_nonneg (by positivity) (crit_nn hn _)
  have hπ : 0 ≤ logMargin n Δ (ε/4) := mul_nonneg (by positivity) (mean_nn hn _)
  have h : 0 ≤ 1 - rate n z := sub_nonneg.mpr (rate_le_one hn hz.le)
  have hl : logMargin n Δ (ε/4) ≤ (1-rate n z) * firstRate n Δ ε ^ ((Δ+1).choose 2) := by
    rw [firstRate,mul_pow,crit_pow hn hΔ,←mul_assoc,logMargin]
    refine mul_le_mul_of_nonneg_right ?_ (mean_nn hn _)
    have hb : 1 ≤ (Δ+1).choose 2 := Nat.choose_pos (by omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+ε/2) hb) h)
    rw [pow_one]
    linarith
  refine ⟨hp,h₂,h₁,hπ,hl.trans ?_,hl⟩
  exact mul_le_one₀ (sub_le_self _ (rate_pos hn _).le) (pow_nonneg hp _)
    (pow_le_one₀ hp h₂)

end
end Flagship.Containers.Routing.Universality.Pivot

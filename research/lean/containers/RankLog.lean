import ScopedPrice

/-!
# Rounding the dyadic rank parameter
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem dyadic_rank (hr : 2 ≤ r) :
    ∃ k : ℕ, 4 ≤ k ∧ r ≤ 2^k ∧ 65536 * (k:ℝ) ≤ 393216 * Real.log r := by
  let t := Nat.clog 2 r
  have ht : r ≤ 2^t := Nat.le_pow_clog (by norm_num) r
  have hs : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ := Real.log_two_gt_d9
  have hl := Real.log_le_log (by norm_num) hs
  have hp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,pow_zero] at ht
    omega
  have hu : 2^(t-1) < r := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hh := Real.log_le_log (by positivity)
    (show (2:ℝ)^(t-1) ≤ r by exact_mod_cast hu.le)
  rw [Real.log_pow] at hh
  have hw : (t:ℝ) = ↑(t-1:ℕ) + (1:ℝ) := by exact_mod_cast (by omega : t = t-1+1)
  have hm : (t:ℝ) ≤ 6 * Real.log r := by
    linarith [mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (t-1) : 0 ≤ ((t-1:ℕ):ℝ))]
  rcases le_total 4 t with hk|hk
  · exact ⟨t,hk,ht,by linarith⟩
  exact ⟨4,le_rfl,ht.trans (Nat.pow_le_pow_right (by norm_num) hk), by push_cast; linarith⟩



end
end Flagship.Containers.Routing

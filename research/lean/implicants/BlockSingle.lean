import BlockPenalty
import BlockShort

/-!
# One-coordinate control of the load and the residual error
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

namespace Family
variable (T : Family V k)

def spent (v : V) := mean (T.ground.erase v) (fun _ => 1/2) (addBack v T.payoff) -
  T.saved.mult * claim T.sets (fun _ => scalar k) T.reward v

theorem spent_yes (hv : v ∈ T.free) : T.spent v = (T.yes hv).gap := rfl

theorem nonneg (hv : v ∈ T.free) : 0 ≤ T.spent v := (T.yes hv).gap_nn

theorem account (hk : 0 < k) (he : T.required E) (hc : E.card ≤ k) (hv : v ∈ E) :
    T.spent v + penalty k * ((k:ℝ) * T.load v - T.total) ≤ 2 * T.gap := by
  have hv' := he.1 hv
  have hl : (E.erase v).card ≤ k-1 := by rw [card_erase_of_mem hv]; omega
  have hs := (T.no hv').short_at (T.reduced he hv') hl
  apply lift_step hk
  rw [T.spent_yes hv',gap]
  linarith only [hs,T.cost_yes hv',
    congrArg (scalar (k-1) * ·) (T.cost_no hv'),congrArg (scalar k * ·) (T.value_split hv')]

theorem cap (hk : 0 < k) (he : T.required E) (hc : E.card ≤ k) (hv : v ∈ E) :
    (k:ℝ) * T.load v ≤ T.total + 4 * T.gap := by
  have h := T.account hk he hc hv
  by_cases ht : (k:ℝ) * T.load v ≤ T.total
  · linarith only [ht,T.gap_nn]
  linarith only [h,mul_le_mul_of_nonneg_right (penalty_lb hk)
    (sub_nonneg.mpr (le_of_not_ge ht)),T.nonneg (he.1 hv)]

theorem budget (hk : 0 < k) (he : T.required E) (hc : E.card ≤ k) :
    (∑ v ∈ E, T.spent v) ≤ 2 * (k:ℝ) * T.gap := by
  have h := sum_le_sum fun v hv => T.account hk he hc (v:=v) hv
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have hn := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
    (show (E.card:ℝ) ≤ k by exact_mod_cast hc) T.total_nn).trans
    (mul_le_mul_of_nonneg_left (T.row he) (Nat.cast_nonneg k)))
  linarith only [h,mul_nonneg (penalty_nn hk) hn,
    mul_le_mul_of_nonneg_right (show (E.card:ℝ) ≤ k by exact_mod_cast hc) T.gap_nn]

end Family

end Stability

end
end Flagship.Containers.Routing.Transversal

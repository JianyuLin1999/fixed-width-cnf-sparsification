import BendTime

/-!
# Robustness of the degree ceiling under a small perturbation
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

structure Small (K ε : ℝ) : Prop where
  nn : 0 ≤ ε
  cap : ε ≤ 1/(4*K)
  cost : 512*K^3*ε ≤ spare K

theorem Small.floor (he : Small K ε) (h : Regime K t) :
    1/(4*K) ≤ rebate t - ε := by
  have hi : 1/(2*K) = 2*(1/(4*K)) := by ring
  linarith only [h.floor,he.cap,hi]

theorem Small.pos (he : Small K ε) (h : Regime K t) : 0 < rebate t - ε :=
  lt_of_lt_of_le (by have := h.pos; positivity) (he.floor h)

theorem Small.change (he : Small K ε) (h : Regime K t) :
    log (t/(rebate t-ε)) ≤ log (t/rebate t) + 4*K*ε := by
  have hp := he.pos h
  have hb := rebate_pos h.time
  have hk := (div_le_iff₀ hp).mpr (show 1 ≤ 4*K*(rebate t-ε) by
    have := h.pos
    linarith only [(div_le_iff₀ (by positivity)).mp (he.floor h)])
  have hh : rebate t/(rebate t-ε) - 1 ≤ 4*K*ε := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hk) he.nn]
  have hl := (log_le_sub_one_of_pos (div_pos hb hp)).trans hh
  rw [log_div hb.ne' hp.ne'] at hl
  rw [log_div h.time.ne' hp.ne',log_div h.time.ne' hb.ne']
  linarith only [hl]

theorem Small.close (he : Small K ε) (h : Regime K t)
    (hd : (rebate t-ε)*d ≤ log (t/(rebate t-ε))) (hu : limit t ≤ d) :
    d - limit t ≤ spare K/16*(d-1) := by
  have hk := h.pos
  have h₁ := h.limit_lo.trans hu
  have hx : 1 ≤ 3*K*(d-1) := by
    linarith only [(div_le_iff₀ (by positivity)).mp (show 1/(3*K) ≤ d-1 by linarith)]
  have hy : d+4*K ≤ 16*K^2*(d-1) := by
    have hp : 0 ≤ d-1 := by linarith [show 0 < 1/(3*K) by positivity]
    have ht : 1+3*K+12*K^2 ≤ 16*K^2 := by nlinarith [h.large]
    linarith only [hx,mul_le_mul_of_nonneg_left hx hk.le,mul_le_mul_of_nonneg_right ht hp]
  have h₂ : rebate t*(d-limit t) ≤ ε * (d+4*K) := by
    linarith only [hd,he.change h,limit_eq h.time]
  have hs : 1/(2*K)*(d-limit t) ≤ ε*(16*K^2*(d-1)) :=
    ((mul_le_mul_of_nonneg_right h.floor (sub_nonneg.mpr hu)).trans h₂).trans
      (mul_le_mul_of_nonneg_left hy he.nn)
  have hh := (div_le_iff₀ (show 0 < 2*K by positivity)).mp
    (show (d-limit t)/(2*K) ≤ ε*(16*K^2*(d-1)) by simpa only [div_eq_inv_mul,mul_one] using hs)
  have hl : 0 ≤ d-1 := by linarith [show 0 < 1/(3*K) by positivity]
  linarith only [hh,mul_le_mul_of_nonneg_right he.cost hl]

theorem Small.degree (he : Small K ε) (h : Regime K t)
    (hd : (rebate t-ε)*d ≤ log (t/(rebate t-ε))) : d ≤ 2*K := by
  have hh := ceiling h.time (limit_eq h.time).le
  rcases le_total d (limit t) with hu|hu
  · linarith [h.large,h.high]
  have hk := h.pos
  have hl : 0 ≤ d-1 := by linarith [h.limit_lo,show 0 < 1/(3*K) by positivity]
  linarith only [hh,h.large,h.high,he.close h hd hu,mul_le_mul_of_nonneg_right h.spare_small hl]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap

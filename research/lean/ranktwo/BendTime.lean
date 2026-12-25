import EdgeScalar

/-!
# Uniform parameters on a compact positive time interval
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

structure Regime (K t : ℝ) : Prop where
  large : 2 ≤ K
  low : 1/K ≤ t
  high : t ≤ K

def spare (K : ℝ) := 1/(100000*K^2)
def limit (t : ℝ) := log (t / rebate t) / rebate t

theorem Regime.pos (h : Regime K t) : 0 < K := by linarith only [h.large]

theorem Regime.time (h : Regime K t) : 0 < t :=
  lt_of_lt_of_le (one_div_pos.mpr h.pos) h.low

theorem spare_pos (hk : 0 < K) : 0 < spare K := by unfold spare; positivity

theorem Regime.spare_small (h : Regime K t) : spare K ≤ 1/4 := by
  have := h.pos
  unfold spare
  field_simp
  nlinarith only [h.large, sq_nonneg (K-2)]

theorem Regime.spare_early (h : Regime K t) : spare K ≤ t^2/100000 := by
  have hs := pow_le_pow_left₀ (one_div_pos.mpr h.pos).le h.low 2
  rw [div_pow,one_pow] at hs
  unfold spare
  have := h.pos
  field_simp at hs ⊢
  exact hs

theorem Regime.spare_late (h : Regime K t) : spare K ≤ 1/(16000*t^2) :=
  one_div_le_one_div_of_le (by have := h.time; positivity)
    (by linarith only [pow_le_pow_left₀ h.time.le h.high 2,sq_nonneg K])

theorem Regime.floor (h : Regime K t) : 1/(2*K) ≤ rebate t := by
  have hk := h.pos
  have hp := (one_div_pos.mpr hk).le
  have hb : rebate (1/K) ≤ rebate t := by
    exact log_le_log (by linarith [safe_time hp])
      (sub_le_sub le_rfl (exp_le_exp.mpr (neg_le_neg h.low)))
  refine le_trans ?_ ((rebate_lo hp).trans hb)
  field_simp
  nlinarith only [h.large,sq_nonneg (K-2)]

theorem Regime.discount (h : Regime K t) : rate t 1 ≤ K := by
  rw [rates h.time one_pos,mul_one]
  have hp := h.pos
  exact (one_div_le_one_div_of_le h.time (by linarith [add_one_le_exp t])).trans
    ((div_le_iff₀ h.time).mpr (by linarith [(div_le_iff₀ hp).mp h.low]))

theorem log_floor (ht : 0 ≤ t) : 2*t/(2+t) ≤ log (1+t) := by
  apply sub_nonneg.mp
  apply up (F:=fun s => log (1+s) - 2*s/(2+s))
    (g:=fun s => 1/(1+s) - 4/(2+s)^2) ht (by simp)
  · intro s hs
    have h := hasDerivAt_id' s
    convert ((h.const_add 1).log (by positivity)).sub
      ((h.const_mul 2).div (h.const_add 2) (by positivity)) using 1 <;> try rfl
    ring
  intro s hs
  rw [sub_nonneg]
  field_simp
  nlinarith [sq_nonneg s]

theorem limit_eq (ht : 0 < t) : rebate t * limit t = log (t/rebate t) :=
  mul_div_cancel₀ _ (rebate_pos ht).ne'

theorem Regime.limit_lo (h : Regime K t) : 1+1/(3*K) ≤ limit t := by
  have ht := h.time
  have hk := h.pos
  have hb := rebate_pos ht
  have he : 1+t ≤ t / rebate t := by
    rw [le_div_iff₀ hb,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (rebate_hi ht.le)
  apply le_of_mul_le_mul_left _ hb
  rw [limit_eq ht]
  refine (mul_le_mul_of_nonneg_right (rebate_hi ht.le) (by positivity)).trans
    (le_trans ?_ ((log_floor ht.le).trans (log_le_log (by positivity) he)))
  have hh : 1/(3*K) ≤ t/(2+t) := by
    have hi := (div_le_iff₀ hk).mp h.low
    field_simp
    nlinarith [h.large]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity :
    0 ≤ t/(1+t))).trans_eq ?_
  field_simp
  ring

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap

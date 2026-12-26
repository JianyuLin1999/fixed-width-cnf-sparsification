import RateUpperSite

/-!
# Lower coefficients tested against a certified price floor
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

variable {t C T : ℝ}

/-- A universal coefficient for the lower stability bound at the optimum. -/
def ValidLower (t C : ℝ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {H G : Graph V} {W : Finset V} {w : V → ℝ},
    ranked H W 2 → (∀ i, 0 < w i) → Hits G H → Costly H w (Fragments.price w G) →
      C * rho H w W ≤ slack H W w t (Fragments.price w G)

theorem ValidLower.floor (h : ValidLower t C) (ht : 0 < t)
    {V : Type} [DecidableEq V] {H : Graph V} {W : Finset V} {w : V → ℝ}
    (hr : ranked H W 2) (hw : ∀ i, 0 < w i) (hf : Costly H w T) :
    C * rho H w W ≤ Dloss H W w t - (t - rebate t)*T := by
  obtain ⟨G,hg,hc⟩ := Precision.optimum hr.base hw
  exact (h hr hw (to_hits hg) hc).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (hf G (to_hits hg)) (curve_pos ht).le) _)

theorem ratio_lower (ht : 0 < t) : rebate t ≤ log (t / rebate t) := by
  have hb := rebate_pos ht
  have he := log_le_sub_one_of_pos (show 0 < rebate t/t by positivity)
  rw [log_div hb.ne' ht.ne'] at he
  have hv : rebate t/t ≤ 1 - rebate t := by
    rw [div_le_iff₀ ht]
    linarith only [(le_div_iff₀ (by positivity)).mp (rebate_hi ht.le)]
  rw [log_div ht.ne' hb.ne']
  linarith only [he,hv]

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

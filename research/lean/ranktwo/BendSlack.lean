import BendCeiling

/-!
# The scalar comparison beyond the original degree cutoff
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

theorem saved_change (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : y ≤ d)
    (h' : u-x ≤ d-y) : saving x y p ≤ saving u d p + 2*(d-y) := by
  have hh : 0 ≤ 2*p-p^2 := by nlinarith [hp.1,hp.2]
  unfold saving
  linarith only [mul_le_mul_of_nonneg_left h' hh,
    mul_le_mul_of_nonneg_right hp.2 (sub_nonneg.mpr hd)]

theorem strain_change (hu : u ≤ d) (h : x ≤ u) (hd : 1 ≤ y)
    (hh : y ≤ d) (hn : 0 ≤ η) (ha : η ≤ 1/4)
    (he : d-y ≤ η/16*(d-1)) :
    η/2 * strain u d + 2*(d-y) ≤ η*strain x y := by
  rw [strain,strain,abs_of_nonpos (sub_nonpos.mpr (hd.trans hh)),
    abs_of_nonpos (sub_nonpos.mpr hd)]
  linarith only [he,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left h hn,mul_le_mul_of_nonneg_left hu hn,sub_nonneg.mpr hh,
    mul_nonneg hn (sub_nonneg.mpr (hd.trans hh))]

theorem robust (h : Regime K t) (he : Small K ε) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ u d : ℝ, 0 ≤ u → u ≤ d →
      (rebate t-ε)*d ≤ log (t/(rebate t-ε)) →
      ∃ p ∈ Set.Icc (0:ℝ) 1, demand t θ u d + spare K/2*strain u d ≤ saving u d p := by
  have hn := spare_pos h.pos
  obtain ⟨θ,hθ,hq⟩ := scalar_slack h.time hn.le h.spare_small h.spare_early h.spare_late
  refine ⟨θ,hθ,?_⟩
  intro u d hu hd hv
  rcases le_total d (limit t) with h₁|h₁
  · obtain ⟨p,hp,hc⟩ := hq u d hu hd
      ((mul_le_mul_of_nonneg_left h₁ (rebate_pos h.time).le).trans_eq (limit_eq h.time))
    exact ⟨p,hp,(add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) (strain_nn hd))).trans hc⟩
  have hk := h.pos
  have hl : 1 ≤ limit t := by linarith [h.limit_lo,show 0 < 1/(3*K) by positivity]
  have hx := le_min hu (zero_le_one.trans hl)
  have hy := min_le_left u (limit t)
  obtain ⟨p,hp,hc⟩ := hq _ _ hx (min_le_right u (limit t)) (limit_eq h.time).le
  have hz : u - min u (limit t) ≤ d - limit t := by
    rcases le_total u (limit t) with h'|h'
    · rw [min_eq_left h']; linarith
    rw [min_eq_right h']; linarith
  have hs := saved_change hp h₁ hz
  have hm := demand_anti h.time hθ hx (zero_le_one.trans hl) hy h₁
  have ha := strain_change hd hy hl h₁ hn.le h.spare_small (he.close h hv h₁)
  exact ⟨p,hp,by linarith only [hs,hm,ha,hc]⟩

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap

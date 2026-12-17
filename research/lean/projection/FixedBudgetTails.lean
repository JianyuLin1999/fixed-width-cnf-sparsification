import ReducedDensity

/-!
# Excluding both oversized and poorly spread incidences
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem low_intensity :
    t⁻¹*ρ*(1-11*ρ) ≤ intensity (sparseRate ρ t)*intensity ρ*(1-8*ρ) := by
  have hp := h.pos
  have ht := inv_pos.mpr h.tp
  have hs : 0 ≤ 1-8*ρ := by linarith only [h.small]
  have hq := h.sparse_pos
  have hr := sub_nonneg.mpr h.one
  have h₁ : sparseRate ρ t*(1-ρ) ≤ intensity (sparseRate ρ t) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (h.sparse_le.trans h.inv) 1) hq).trans
      (intensity_ge hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (intensity_ge hp.le)
    (mul_nonneg hp.le hr) (intensity_nn hq)) hs)
  have h₂ : 1-10*ρ ≤ (1-ρ)^2*(1-8*ρ) := by
    linarith only [mul_nonneg (sq_nonneg ρ) hs,sq_nonneg ρ]
  have h₃ : 1-11*ρ ≤ (1-ρ)^3*(1-8*ρ) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hr,sq_nonneg ρ]
  unfold sparseRate
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos ht hp).le]

theorem tail_saving : (1-ρ)*(Real.exp (ρ/2)-1) ≤ ρ/2-ρ^2/4 := by
  have hp := h.pos
  have ht : ρ/2 < 1 := by linarith only [h.small]
  have hu := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ ρ/2 by positivity) ht
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) (sub_nonneg.mpr h.one)).trans ?_
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
  have hh := sub_pos.mpr ht
  rw [mul_assoc,sub_mul (1 / (1-ρ/2)),div_mul_cancel₀ _ hh.ne']
  linarith only [show 0 ≤ ρ^3 by positivity]

theorem margin : (t*x+t*y)*Real.log 2 + 29*t ≤ ρ^2*(t*x*y)/4 := by
  have hx := mul_le_mul_of_nonneg_left h.first (sq_nonneg ρ)
  have hy := mul_le_mul_of_nonneg_left h.second (sq_nonneg ρ)
  have hx' := le_mul_of_one_le_right h.tp.le h.x1
  have hy' := le_mul_of_one_le_right h.tp.le h.y1
  have hs : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_of_le_one_right (by linarith only [hx',hy',h.many] : 0 ≤ t*x+t*y) hs,
    hx',hy',h.many,mul_le_mul_of_nonneg_left (h.square.trans hx) (mul_pos h.tp h.yp).le,
    mul_le_mul_of_nonneg_left (h.square.trans hy) (mul_pos h.tp h.xp).le]

theorem threshold {z : ℝ} (hz : z + 29*t ≤ 0) :
    Real.exp z ≤ 1/(32*surcharge t w^4) := by
  have he : (32:ℝ) ≤ Real.exp 5 := by
    simpa [show (2:ℝ)^5=32 by norm_num] using pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 5
  rw [h.surge,← Real.exp_nat_mul,le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  push_cast
  linarith only [hz,h.many]

theorem sparse_failure {L R : Type} [Fintype L] [Fintype R]
    (hL : size L = t*x) (hR : size R = t*y) :
    Real.exp (failRate L R ρ (barrier ρ t x y) (sparseRate ρ t) ρ) ≤ 1/(32*surcharge t w^4) := by
  have hs := mul_le_mul_of_nonneg_right h.low_intensity
    (mul_pos (mul_pos h.tp h.xp) (mul_pos h.tp h.yp)).le
  have he : t⁻¹*ρ*(1-11*ρ)*(t*x*(t*y)) = ρ*(1-11*ρ)*(t*x*y) := by
    have ht := h.tp
    field_simp
  rw [he] at hs
  apply h.threshold
  rw [failRate,size_prod,hL,hR,barrier]
  linarith only [hs,h.margin,mul_nonneg (sq_nonneg ρ) (mul_pos (mul_pos h.tp h.xp) h.yp).le]

theorem sparse_over {L R : Type} [Fintype L] [Fintype R]
    (hL : size L = t*x) (hR : size R = t*y) :
    mass (source (sparseRate ρ t)) (univ.filter fun H : Matrix L R => ¬((H.card:ℝ) ≤ t*x*y))
      ≤ 1/(32*surcharge t w^4) := by
  have hp := h.pos
  refine (deviate (s:=ρ/2) (b:=t*x*y) univ h.sparse_pos _ (fun H he => by
    rw [inter_univ]
    exact mul_le_mul_of_nonneg_left (lt_of_not_ge (mem_filter.mp he).2).le (by positivity))).trans ?_
  rw [card_univ,← size,size_prod,hL,hR]
  apply h.threshold
  have hs := mul_le_mul_of_nonneg_right (intensity_le (sparseRate ρ t))
    (sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ ρ/2)))
  have he : sparseRate ρ t*(Real.exp (ρ/2)-1)*(t*x*(t*y)) = (1-ρ)*(Real.exp (ρ/2)-1)*(t*x*y) := by
    have ht := h.tp
    rw [sparseRate]
    field_simp
  have h₁ := mul_le_mul_of_nonneg_right hs (mul_pos (mul_pos h.tp h.xp) (mul_pos h.tp h.yp)).le
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h.tail_saving (mul_pos (mul_pos h.tp h.xp) h.yp).le
  linarith only [h₁,h₂,h.margin,mul_nonneg (add_pos (mul_pos h.tp h.xp) (mul_pos h.tp h.yp)).le
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end Regime

end
end Robust

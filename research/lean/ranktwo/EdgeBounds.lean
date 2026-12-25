import EdgeConvex

/-!
# Quadratic bounds for changes of the even part
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem derivative_hi (hx : 0 < x) : slope x + 1/2 ≤ x/6 := by
  rcases le_or_gt 3 x with hl|hl
  · linarith [slope_hi hx]
  have h : x^2/12 ≤ (barrier (1/5) x)^2 - barrier (1/5) x := by
    have hn := mul_nonneg (show 0 ≤ x^4 by positivity)
      (show 0 ≤ 240 - x^2 by nlinarith)
    unfold barrier
    field_simp
    linarith only [hn]
  have ha := barGap hx (show (0:ℝ) ≤ 1/5 by norm_num)
  have hb := mul_nonneg (sub_nonneg.mpr (below hx.le)) ha.le
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [riccati hx,h,hb]

theorem derivative_lo (hx : 0 < x) (hy : x ≤ 2) :
    x/(6+x^2/4) ≤ slope x + 1/2 := by
  have h : x * (x/(6+x^2/4)) ≤
      barrier (1/6) x - barrier (1/6) x ^ 2 + x^2/4 := by
    have hn := mul_nonneg (show 0 ≤ x^4 by positivity)
      (show 0 ≤ 576 - 16*x^2 + x^4 by nlinarith [sq_nonneg (x^2)])
    unfold barrier
    field_simp
    linarith only [hn]
  have ha := barGap hx (show (0:ℝ) ≤ 1/6 by norm_num)
  have hb := mul_nonneg (sub_nonneg.mpr (above hx.le hy)) ha.le
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [riccati hx,h,hb]

theorem change_d (hx : 0 < x) (k : ℝ) :
    HasDerivAt (fun z => evenPart z - z^2/k) (slope x + 1/2 - 2*x/k) x := by
  convert (ederiv hx).sub (((hasDerivAt_id' x).pow 2).div_const k) using 1 <;>
    first | rfl | norm_num

theorem change_hi (hx : 0 ≤ x) (hy : x ≤ y) :
    evenPart y - evenPart x ≤ (y^2-x^2)/12 := by
  have hc : ContinuousOn (fun z => evenPart z - z^2/12) (Set.Icc x y) :=
    (econt.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hx))).sub
      (by fun_prop)
  by_contra! hh
  obtain ⟨z,hz,_,he⟩ := lastDrop
    (F:=fun z => (evenPart x - x^2/12) - (evenPart z - z^2/12))
    (g:=fun z => -(slope z + 1/2 - 2*z/12)) hy (by simp) (by linarith)
    (continuousOn_const.sub hc)
    fun z hz => (change_d (hx.trans_lt hz.1) 12).const_sub _
  linarith [derivative_hi (hx.trans_lt hz.1)]

theorem change_lo (hx : 0 ≤ x) (hy : x ≤ y) (hu : y ≤ 2) :
    (y^2-x^2)/(12+y) ≤ evenPart y - evenPart x := by
  have hc : ContinuousOn (fun z => evenPart z - z^2/(12+y)) (Set.Icc x y) :=
    (econt.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hx))).sub
      (by fun_prop)
  by_contra! hh
  obtain ⟨z,hz,_,he⟩ := lastDrop
    (F:=fun z => (evenPart z - z^2/(12+y)) - (evenPart x - x^2/(12+y)))
    (g:=fun z => slope z + 1/2 - 2*z/(12+y)) hy (by simp)
    (by rw [sub_div] at hh; linarith)
    (hc.sub continuousOn_const)
    fun z hz => (change_d (hx.trans_lt hz.1) _).sub_const _
  have hp := hx.trans_lt hz.1
  have ha := hz.2.le.trans hu
  have hd : 2*z/(12+y) ≤ z/(6+z^2/4) := by
    have := hp.trans hz.2
    field_simp
    nlinarith [hz.2]
  exact (sub_nonneg.mpr (hd.trans (derivative_lo hp ha))).not_gt he

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

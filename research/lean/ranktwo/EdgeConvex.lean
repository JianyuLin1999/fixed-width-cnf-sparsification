import EdgeBarrier

/-!
# Convexity and monotonicity of the one-site rate
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem increasing (hx : 0 < x) (hy : x ≤ y) : slope x ≤ slope y := by
  apply rising hy (g:=fun z => 2*exp z*(evenPart z-1)/(exp z-1)^2)
  · intro z hz
    have hp := hx.trans_le hz.1
    have hd := den hp
    have he := hasDerivAt_exp z
    have hn := (((hasDerivAt_id' z).const_sub 1).mul he).sub_const 1
    convert hn.div ((he.sub_const 1).pow 2) (pow_ne_zero 2 hd.ne') using 1 <;> try rfl
    simp only [evenPart,keq hp,Pi.pow_apply,Pi.mul_apply]
    field_simp
    ring
  intro z hz
  have h := sub_nonneg.mpr (even_one (hx.trans_le hz.1).le)
  positivity

theorem slope_hi (_hx : 0 < x) : slope x ≤ 0 := by
  have h := add_one_le_exp (-x)
  rw [exp_neg] at h
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right h (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at hh
  linarith

theorem kmean (hx : 0 ≤ x) (hy : x < y) :
    ∃ z ∈ Set.Ioo x y, kernel y - kernel x = slope z * (y-x) := by
  obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope kernel hy
    (kcont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hx))) fun z hz =>
      (kderiv (hx.trans_lt hz.1)).differentiableAt.differentiableWithinAt
  rw [(kderiv (hx.trans_lt hz.1)).deriv] at h
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hy).ne').mp h).symm⟩

theorem slope_lo (hx : 0 < x) : 0 ≤ slope x + 1/2 := by
  obtain ⟨z,hz,h⟩ := kmean le_rfl hx
  have hh := even_one hx.le
  unfold evenPart at hh
  rw [kzero,sub_zero] at h
  apply nonneg_of_mul_nonneg_left _ hx
  nlinarith only [h,hh,mul_le_mul_of_nonneg_right (increasing hz.1 hz.2.le) hx.le]

theorem kdec (hx : 0 ≤ x) (hy : x ≤ y) : kernel y ≤ kernel x := by
  rcases hy.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨z,hz,he⟩ := kmean hx h
  exact sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (slope_hi (hx.trans_lt hz.1)) (sub_nonneg.mpr h.le)))

theorem kline (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) :
    (kernel y - kernel x)*(z-x) ≤ (kernel z - kernel x)*(y-x) := by
  rcases hy.eq_or_lt with rfl|h
  · simp
  rcases hz.eq_or_lt with rfl|h'
  · exact le_rfl
  obtain ⟨a,ha,he⟩ := kmean hx h
  obtain ⟨b,hb,hf⟩ := kmean (hx.trans h.le) h'
  have hp := increasing (hx.trans_lt ha.1) (ha.2.trans hb.1).le
  have hr := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h'.le))
  rw [show kernel z-kernel x = kernel z-kernel y + (kernel y-kernel x) by ring,he,hf]
  linarith only [hr]

theorem rate_dec (ht : 0 < t) (hx : 0 ≤ x) (hy : x ≤ y) : rate t y ≤ rate t x :=
  div_le_div_of_nonneg_right (kdec (mul_nonneg ht.le hx)
    (mul_le_mul_of_nonneg_left hy ht.le)) ht.le

theorem rate_line (ht : 0 < t) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z) :
    (rate t y - rate t x)*(z-x) ≤ (rate t z - rate t x)*(y-x) := by
  have hh := kline (mul_nonneg ht.le hx) (mul_le_mul_of_nonneg_left hy ht.le)
    (mul_le_mul_of_nonneg_left hz ht.le)
  unfold rate
  field_simp
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

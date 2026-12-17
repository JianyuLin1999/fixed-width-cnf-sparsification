import SquareMoment

/-!
# A large residual under the fractional-power tilt
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem earlier (ha : 0 ≤ a) (hat : a ≤ t) (hb : Based H W) :
    1 - Sprinkle.Z H W a ∅ ≤ D H W t ∅ := by
  refine le_trans ?_ (one_sub (ha.trans hat) hb.empty_ok W)
  apply sub_le_sub_left
  rw [start,show t=t-a+a by ring,←law_union]
  conv_rhs => rw [←law_const W (t-a) (Sprinkle.Z H W a ∅)]
  exact law_mono (sub_nonneg.mpr hat) fun X _ => Z_anti ha H W (empty_subset X)

theorem boost (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m) (hr : Based H W)
    (he : D H W (m*a+b) ∅ ≤ (m:ℝ)*k) :
    1 ≤ 4^k * law W a (Sprinkle.tilt H W b m) := by
  have hz := Z_pos (show 0 ≤ (m:ℝ)*a+b by positivity) hr.empty_ok W
  have ht := (aggregate ha hb hm hr).1
  have hv := Real.log_le_log hz (tilt_compare ha hb hm H W)
  rw [Real.log_pow] at hv
  have hl : -(k:ℝ) ≤ Real.log (law W a (Sprinkle.tilt H W b m)) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    unfold D at he
    linarith
  have hc : Real.exp (k:ℝ) ≤ 4^k := by
    simpa only [mul_one] using (Real.exp_nat_mul 1 k).le.trans
      (pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_three]) k)
  have hh := Real.exp_le_exp.mpr hl
  rw [Real.exp_neg,Real.exp_log ht] at hh
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp hh |>.trans
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hc ht.le))

theorem weighted (hr : ranked H W (2*k)) (hq : 0 < q) (ha : 32*q ≤ a) (hb : 0 ≤ b)
    (hm : 0 < m) (he : D H W (m*a+b) ∅ ≤ (m:ℝ)*k) :
    (a*2^k) * law W a (fun X => Sprinkle.tilt H W b m X * bill q (big H (2*k) X)) ≤
      q * D H W (m*a+b) ∅ * law W a (Sprinkle.tilt H W b m) := by
  have ha' : 0 < a := by linarith
  let T := (m:ℝ)*a+b
  have hat : a ≤ T := by
    have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold T
    nlinarith
  let f := Sprinkle.tilt H W b m
  have hn := D_nn (ha'.le.trans hat) hr.base.empty_ok W
  have hc : (a*32^k) * law W a (fun X => f X * bill q (big H (2*k) X)) ≤
      q * law W a (fun X => okay H X * bill (odds a) (live H X)) := by
    rw [←law_scale,←law_scale]
    refine law_mono ha'.le fun X _ => ?_
    by_cases hx : Legal H X
    · have hw : f X ≤ 1 := Real.rpow_le_one (Z_nonneg hb _ _ _) (Z_le hb _ _ _) (by positivity)
      rw [okay,if_pos hx,one_mul]
      refine le_trans ?_ (big_charge hq ha H X k)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (bill_pos hq.le _) hw) (by positivity)
    · simp only [f,tilt_zero hm hx,okay,if_neg hx,zero_mul,mul_zero,le_refl]
  apply le_of_mul_le_mul_left _ (show 0 < (16:ℝ)^k by positivity)
  rw [←mul_assoc,show (16:ℝ)^k * (a*2^k) = a * 32^k by
    rw [←mul_left_comm,←mul_pow]; norm_num]
  refine hc.trans ((mul_le_mul_of_nonneg_left (live_mean hr ha') hq.le).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (earlier ha'.le hat hr.base) (by positivity)) hq.le) ?_
  have hu := boost ha'.le hb hm hr.base he
  have hg : (4:ℝ)^k*(q*D H W T ∅) ≤ 4^k*(q*D H W T ∅)*(4^k*law W a f) :=
    le_mul_of_one_le_right (by positivity) hu
  refine le_trans (by ring_nf; exact le_rfl) (hg.trans ?_)
  rw [show (16:ℝ)^k=4^k*4^k by rw [←mul_pow]; norm_num]
  exact le_of_eq (by unfold f T; ring)

end
end Flagship.Containers.Routing.Square

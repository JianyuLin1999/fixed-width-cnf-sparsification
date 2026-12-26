import RateSmall

/-!
# Absorbing deletion losses without rescaling the repair costs
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem short_slack (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w τ)
    (ht : Regime K t) (he : Small K ε) (h : Control H W w t ε) (hsh : t ≤ 1) :
    2*τ + spare K*shortEvidence K/8 * defects H W w ≤
      (2+rate t 1)*speed H W w t + 4*K*ε*losses H W w := by
  have hp := (Profile.safe hr.base ht.time.le (fun v _ => hw v)).1
  have hh := short_mean hr (h.forced hr.base hw ht he) hw (h.short_degree hr.base hw ht he hsh)
    ht.low hsh (by linarith [ht.large])
  apply le_of_mul_le_mul_right _ hp
  rw [speed_eq hr.base ht.time hw,add_mul _ (4*K*ε*losses H W w),mul_assoc (2+rate t 1),
    div_mul_cancel₀ _ hp.ne']
  linarith only [average_edit_mark hr hw hc ht he h,
    mul_le_mul_of_nonneg_left hh (spare_pos ht.pos).le]

theorem short_absorb (ht : Regime K t) (ha : 0 ≤ a) (hsh : t ≤ 1)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hg : r ≤ repairRate 2*d) (hl : e ≤ lossRate 2*d)
    (hs : 2*T + spare K*shortEvidence K/8*d ≤ (2+rate t 1)*x + 4*K*(shortSlope K*(t-a))*e) :
    2/(2+rate t 1)*T + shortSlope K*r ≤ x := by
  have hk := ht.pos
  have hp := shortSlope_pos hk
  have h₀ := rate_pos ht.time zero_le_one
  have hc : 0 < 2+rate t 1 := by positivity
  have hh : shortSlope K*(30000*K) = spare K*shortEvidence K/8 :=
    div_mul_cancel₀ _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2+K)*shortSlope K by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*K*shortSlope K by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ht.discount (mul_nonneg hp.le hr)
  have h₄ := mul_le_mul_of_nonneg_right (show t-a ≤ 1 by linarith only [hsh,ha])
    (show 0 ≤ 4*K*shortSlope K*e by positivity)
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ hc.ne']
  have h₅ : (2+K)*repairRate 2 + 4*K*lossRate 2 ≤ 30000*K := by
    unfold repairRate stepCost lossRate
    linarith only [ht.large]
  rw [←hh] at hs
  linarith only [hs,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right h₅ (mul_nonneg hp.le hd)]

theorem short_speed (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (ht : Regime K t) (ha : 0 ≤ a) (ha' : a ≤ t) (hsh : t ≤ 1)
    (h : Control H W w t (shortSlope K*(t-a))) :
    2/(2+rate t 1)*T + shortSlope K*rho H w W ≤ speed H W w t := by
  have he := short_small ht hsh ha ha'
  have hf : Free H W := fun i _ => h.forced hr.base hw ht he i
  have hd := h.short_degree hr.base hw ht he hsh
  exact short_absorb ht ha hsh (defects_nn hw H W) (rho_nn hw H W) (losses_nn hw H W)
    (global_cost hw le_rfl hd hf) (losses_cost hw le_rfl hd hf) (short_slack hr hw hc ht he h hsh)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

import RepairGreedy
import RepairLedger

/-!
# Absorbing the two edit costs on a compact interval
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

def absorbCost (K : ℝ) := (2+K)*repairRate (2*K) + 4*K^2*lossRate (2*K)

def editSlope (K : ℝ) :=
  min (min (1/(4*K^2)) (spare K/(512*K^4))) ((spare K*evidence K/8)/absorbCost K)

theorem absorb_pos (hk : 0 < K) : 0 < absorbCost K := by
  unfold absorbCost repairRate stepCost lossRate
  positivity

theorem editSlope_pos (hk : 0 < K) : 0 < editSlope K := by
  have := spare_pos hk
  have := evidence_pos hk
  have := absorb_pos hk
  unfold editSlope
  positivity

theorem edit_small (ht : Regime K t) (ha : 0 ≤ a) (ha' : a ≤ t) :
    Small K (editSlope K*(t-a)) := by
  have hk := ht.pos
  have hp := editSlope_pos hk
  have hb : editSlope K*(t-a) ≤ editSlope K*K :=
    mul_le_mul_of_nonneg_left (by linarith [ht.high]) hp.le
  have hl : editSlope K ≤ min (1/(4*K^2)) (spare K/(512*K^4)) := min_le_left _ _
  refine ⟨mul_nonneg hp.le (sub_nonneg.mpr ha'),hb.trans (le_div_iff₀
    (by positivity) |>.mpr ?_),?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp (hl.trans (min_le_left _ _))]
  linarith only [(le_div_iff₀ (by positivity)).mp (hl.trans (min_le_right _ _)),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 512*K^3 by positivity)]

theorem absorb_edit (ht : Regime K t) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hg : r ≤ repairRate (2*K)*d) (hl : e ≤ lossRate (2*K)*d)
    (hs : 2*T + spare K*evidence K/8*d ≤ (2+rate t 1)*x + 4*K*(editSlope K*(t-a))*e) :
    2/(2+rate t 1)*T + editSlope K*r ≤ x := by
  have hk := ht.pos
  have hp := editSlope_pos hk
  have h₀ := rate_pos ht.time zero_le_one
  have hc : 0 < 2+rate t 1 := by positivity
  have hh := (le_div_iff₀ (absorb_pos hk)).mp
    (show editSlope K ≤ (spare K*evidence K/8)/absorbCost K from min_le_right _ _)
  have h₁ := mul_le_mul_of_nonneg_left hg (show 0 ≤ (2+K)*editSlope K by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*K^2*editSlope K by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ht.discount (mul_nonneg hp.le hr)
  have h₄ := mul_le_mul_of_nonneg_right (show t-a ≤ K by linarith only [ht.high,ha])
    (show 0 ≤ 4*K*editSlope K*e by positivity)
  apply le_of_mul_le_mul_left _ hc
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ hc.ne']
  unfold absorbCost at hh
  linarith only [hs,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hh hd]

theorem edit_speed (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (ht : Regime K t) (ha : 0 ≤ a) (ha' : a ≤ t)
    (h : Control H W w t (editSlope K*(t-a))) :
    2/(2+rate t 1)*T + editSlope K*rho H w W ≤ speed H W w t := by
  have he := edit_small ht ha ha'
  have hf : Free H W := fun i _ => h.forced hr.base hw ht he i
  have hd := h.bound hr.base hw ht he
  have hl : 2 ≤ 2*K := by linarith [ht.large]
  exact absorb_edit ht ha (defects_nn hw H W) (rho_nn hw H W) (losses_nn hw H W)
    (global_cost hw hl hd hf) (losses_cost hw hl hd hf) (paid_edit_slack hr hw hc ht he h)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

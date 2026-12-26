import RepairError
import BendLedger

/-!
# The retained slack with the edit perturbation
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem cost_edit_mark (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w τ)
    (ht : Regime K t) (he : Small K ε) (h : Control H W w t ε) :
    ∃ θ ∈ Set.Icc (0:ℝ) 1, ∀ C ⊆ W, 2*τ + spare K/2*Gap.mark H W w C ≤ charge H W w t θ C := by
  obtain ⟨θ,hθ,hq⟩ := robust ht he
  refine ⟨θ,hθ,?_⟩
  intro C hs
  have hp (i : V) (hi : i ∈ C) := hq (deg H (W \ C) w i) (deg H W w i)
    (degree_nn hw _ _ _) (by
      rw [degree_split hs H w i]
      exact le_add_of_nonneg_right (degree_nn hw _ _ _)) (h.cap hr.base hw ht he (hs hi))
  choose! p hp hle using hp
  rw [charge,←mixed_charge hs H w t θ,le_sub_iff_add_le,add_assoc]
  refine le_trans ?_ (removal hr (h.forced hr.base hw ht he) hw hc hs hp)
  rw [mark_eq hs,Finset.mul_sum,←sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
  linarith only [mul_le_mul_of_nonneg_left (hle i hi) (hw i).le]

theorem average_edit_mark (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w τ)
    (ht : Regime K t) (he : Small K ε) (h : Control H W w t ε) :
    (2*τ) * survive H W w t +
      spare K/2 * mean W w t (fun X => okay H X * Gap.mark H W w (blocked H W X)) ≤
    (2+rate t 1) * paid H W w t w + 4*K*ε*survive H W w t*losses H W w := by
  obtain ⟨θ,hθ,hh⟩ := cost_edit_mark hr hw hc ht he h
  apply le_trans _ (charge_edit_error hr hw ht he h hθ)
  rw [survive,←Profile.times,←Profile.times,←mean_add]
  apply Profile.monotone ht.time.le (fun i _ => (hw i).le)
  intro X _
  linarith only [mul_le_mul_of_nonneg_left (hh _ (block_sub H W X)) (ok_nn H X)]

theorem paid_edit_slack (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (hc : Costly H w τ)
    (ht : Regime K t) (he : Small K ε) (h : Control H W w t ε) :
    2*τ + spare K*evidence K/8 * defects H W w ≤
      (2+rate t 1)*speed H W w t + 4*K*ε*losses H W w := by
  have hp := (Profile.safe hr.base ht.time.le (fun v _ => hw v)).1
  have hh := mean_mark hr (h.forced hr.base hw ht he) hw (h.bound hr.base hw ht he)
    ht.low ht.high (by linarith [ht.large])
  apply le_of_mul_le_mul_right _ hp
  rw [speed_eq hr.base ht.time hw,add_mul _ (4*K*ε*losses H W w),mul_assoc (2+rate t 1),
    div_mul_cancel₀ _ hp.ne']
  linarith only [average_edit_mark hr hw hc ht he h,
    mul_le_mul_of_nonneg_left hh (spare_pos ht.pos).le]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

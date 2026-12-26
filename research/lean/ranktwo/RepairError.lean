import RepairExposure
import RepairDrops
import BendError

/-!
# First-order error controlled by positive neighbourhood drops
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V}
variable {W U X Y Z S A B C D E F R P Q : Finset V}
variable {v i j l : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d e h k m p q r s t u x y z J L θ δ T K ε η μ τ : ℝ}

theorem site_error (ht : Regime K t) (he : Small K ε) (hd : 0 ≤ d) (hd' : d ≤ 2*K) (hx : 0 ≤ x)
    (hp : 0 ≤ e) (hed : e ≤ d)
    (ha : a ≤ exp (-(rebate t*d)+ε*e)*x) :
    d*a - rate (rebate t) d*(x-a) ≤ 4*K*ε*x*e := by
  have hk := ht.pos
  have hb := rebate_pos ht.time
  have hm : rate (rebate t) d ≤ 2*K := by
    apply (rate_dec hb le_rfl hd).trans
    rw [rate,mul_zero,kzero,div_le_iff₀ hb]
    linarith only [(div_le_iff₀ (by positivity)).mp ht.floor]
  have hc : ε*e ≤ 1/2 := by
    refine (mul_le_mul he.cap (hed.trans hd') hp (by positivity)).trans ?_
    field_simp
    linarith
  have hs := exp_half (mul_nonneg he.nn hp) hc
  have hy : exp (rebate t*d)*a ≤ (1+2*(ε*e))*x := by
    refine (mul_le_mul_of_nonneg_left ha (exp_pos _).le).trans ?_
    rw [←mul_assoc,←exp_add,add_neg_cancel_left]
    exact mul_le_mul_of_nonneg_right hs hx
  have hz := mul_le_mul_of_nonneg_left hy (rate_pos hb hd).le
  have hr := mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_nonneg he.nn hp) hx)
  linarith only [hz,hr,congrArg (· * a) (rate_id hb hd)]

theorem global_edit_error (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (ht : Regime K t) (he : Small K ε) (h : Control H W w t ε) :
    mean W w t (fun X => okay H X * globalGap H W w t (blocked H W X)) ≤
      4*K*ε*survive H W w t * losses H W w := by
  have hp := (Profile.safe hr.base ht.time.le (fun v _ => hw v)).1
  simp only [globalGap,crossCost,mul_sub]
  rw [mean_sub,available_sum,paid_sum,freeSum,paid,losses,←sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun v hv => ?_
  have ha : allow H W w t v ≤ exp (-(rebate t*deg H W w v)+ε*drop H w W (adj H W v)) *
      survive H W w t := by
    apply le_trans _ (h _ (adj_sub H W v))
    refine restrict_mean hw ht.time.le (adj_sub H W v) ?_
    intro X _ hx
    refine disjoint_left.mpr ?_
    intro y hy hY
    exact hx _ (adj_mem.mp hy).2 (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem hY)))
  have hs := site_error ht he (degree_nn hw H W v) (h.bound hr.base hw ht he v hv) hp.le
    (drop_nn _ _ _ _) (drop_le hw H (adj_sub H W v)) ha
  linarith only [mul_le_mul_of_nonneg_left hs (hw v).le]

theorem charge_edit_error (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (ht : Regime K t) (he : Small K ε) (h : Control H W w t ε)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    mean W w t (fun X => okay H X * charge H W w t θ (blocked H W X)) ≤
      (2+rate t 1) * paid H W w t w + 4*K*ε*survive H W w t*losses H W w := by
  let B := fun X => okay H X * ∑ i ∈ blocked H W X, w i
  let L := fun X => okay H X * localGap H W w t (blocked H W X)
  let A := fun X => okay H X * globalGap H W w t (blocked H W X)
  refine le_trans (b:=mean W w t (fun X =>
    (2+rate t 1)*B X + (1-θ)*L X + θ*A X)) (mean_congr ?_).le ?_
  · intro X _
    unfold charge B L A
    ring
  rw [mean_add,mean_add,Profile.times,Profile.times,Profile.times]
  have hl : mean W w t L ≤ 0 := local_mean hr (h.forced hr.base hw ht he) hw ht.time
  have ha : mean W w t A ≤ 4*K*ε*survive H W w t*losses H W w :=
    global_edit_error hr hw ht he h
  have hb : mean W w t B = paid H W w t w := paid_sum H W w t w
  have hp := (Profile.safe hr.base ht.time.le (fun v _ => hw v)).1
  have hk := ht.pos
  have hn := he.nn
  have hd := losses_nn hw H W
  rw [hb]
  refine add_le_add (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ.2) hl)) ?_
  exact (mul_le_mul_of_nonneg_left ha hθ.1).trans (mul_le_of_le_one_left (by positivity) hθ.2)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

import BendExposure
import BendAverage

/-!
# Only deviations from degree one contribute to the perturbation
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

theorem exp_half (hx : 0 ≤ x) (hu : x ≤ 1/2) : exp x ≤ 1+2*x := by
  have h : x < 1 := by linarith
  refine (exp_bound_div_one_sub_of_interval hx h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  nlinarith

theorem site (ht : Regime K t) (he : Small K ε) (hd : 0 ≤ d) (hd' : d ≤ 2*K) (hx : 0 ≤ x)
    (ha : a ≤ exp (-(rebate t*d)+ε*penalty d)*x) :
    d*a - rate (rebate t) d*(x-a) ≤ 8*K*ε*x*(d*|1-d|) := by
  have hk := ht.pos
  have hb := rebate_pos ht.time
  have hm : rate (rebate t) d ≤ 2*K := by
    apply (rate_dec hb le_rfl hd).trans
    rw [rate,mul_zero,kzero,div_le_iff₀ hb]
    linarith only [(div_le_iff₀ (by positivity)).mp ht.floor]
  have hp := penalty_nn hd
  have hc : ε*penalty d ≤ 1/2 := by
    refine (mul_le_mul he.cap ((min_le_left _ _).trans hd') hp (by positivity)).trans ?_
    field_simp
    linarith
  have hs := exp_half (mul_nonneg he.nn hp) hc
  have hy : exp (rebate t*d)*a ≤ (1+2*(ε*penalty d))*x := by
    refine (mul_le_mul_of_nonneg_left ha (exp_pos _).le).trans ?_
    rw [←mul_assoc,←exp_add,add_neg_cancel_left]
    exact mul_le_mul_of_nonneg_right hs hx
  have hz := mul_le_mul_of_nonneg_left hy (rate_pos hb hd).le
  have hr := mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_nonneg he.nn hp) hx)
  have hu := mul_le_mul_of_nonneg_left (penalty_le hd)
    (mul_nonneg (mul_nonneg hk.le he.nn) hx)
  linarith only [hz,hr,hu,congrArg (· * a) (rate_id hb hd)]

theorem global_error (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (ht : Regime K t) (he : Small K ε) (h : Tolerant H W w t ε) :
    mean W w t (fun X => okay H X * globalGap H W w t (blocked H W X)) ≤
      8*K*ε*survive H W w t * defects H W w := by
  have hp := (Profile.safe hr.base ht.time.le (fun v _ => hw v)).1
  have hk := ht.pos
  have hn := he.nn
  have hl : dev H W w ≤ defects H W w :=
    (le_add_of_nonneg_right (edges_nn hw (common_nn hw H W) H W)).trans
      (le_add_of_nonneg_right (edges_nn hw (paths_nn hw H W) H W))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
  simp only [globalGap,crossCost,mul_sub]
  rw [mean_sub,available_sum,paid_sum,freeSum,paid,dev,rowSum,←sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun v hv => ?_
  have ha : allow H W w t v ≤ exp (-(rebate t*deg H W w v)+ε*penalty (deg H W w v)) *
      survive H W w t := by
    apply le_trans _ (h _ (adj_sub H W v))
    refine restrict_mean hw ht.time.le (adj_sub H W v) ?_
    intro X _ hx
    refine disjoint_left.mpr ?_
    intro y hy hY
    exact hx _ (adj_mem.mp hy).2 (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (mem_insert_of_mem hY)))
  have hs := site ht he (degree_nn hw H W v) (h.bound hr.base hw ht he v hv) hp.le ha
  linarith only [mul_le_mul_of_nonneg_left hs (hw v).le]

theorem charge_error (hr : ranked H W 2) (hw : ∀ v, 0 < w v)
    (ht : Regime K t) (he : Small K ε) (h : Tolerant H W w t ε)
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    mean W w t (fun X => okay H X * charge H W w t θ (blocked H W X)) ≤
      (2+rate t 1) * paid H W w t w + 8*K*ε*survive H W w t*defects H W w := by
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
  have ha : mean W w t A ≤ 8*K*ε*survive H W w t*defects H W w :=
    global_error hr hw ht he h
  have hb : mean W w t B = paid H W w t w := paid_sum H W w t w
  have hp := (Profile.safe hr.base ht.time.le (fun v _ => hw v)).1
  have hk := ht.pos
  have hn := he.nn
  have hd := defects_nn hw H W
  rw [hb]
  refine add_le_add (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ.2) hl)) ?_
  exact (mul_le_mul_of_nonneg_left ha hθ.1).trans (mul_le_of_le_one_left (by positivity) hθ.2)

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap

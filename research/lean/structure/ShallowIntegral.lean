import ShallowDerivative

/-!
# Integration of the linear and quadratic terms
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


def primitive (b t : ℝ) := t - b*Real.log t + 10368*b^2/t

def saving (b t : ℝ) := t - 216*b - b*Real.log (t/(144*b)) + 10368*b^2/t

theorem primitive_rate (ht : 0 < t) (b : ℝ) :
    HasDerivAt (primitive b) (1-error (b/t)) t := by
  have h := ((hasDerivAt_id' t).sub ((Real.hasDerivAt_log ht.ne').const_mul b)).add
    ((hasDerivAt_const t (10368*b^2)).div (hasDerivAt_id' t) ht.ne')
  refine h.congr_deriv ?_
  unfold error
  simp only [div_eq_mul_inv]
  ring

theorem difference (ht : 0 < t) (hb : 0 < b) :
    primitive b t - primitive b (144*b) = saving b t := by
  rw [primitive,primitive,saving,Real.log_div ht.ne' (by positivity)]
  field_simp
  ring

theorem integrated (hb : Based H W) (hg : LinearPairs H d) (hd : 0 < d)
    (hq : 0 < q) (ht : 144*d*q ≤ t) (hu : t ≤ 1) (hx : 0 ≤ x)
    (hh : Heavy q x H) :
    saving (d*q) t * (x/q) ≤ loss (odds t) H W := by
  let F (a : ℝ) := loss (odds a) H W - primitive (d*q) a * (x/q)
  let f (a : ℝ) := instant H W a - (1-error (d*q/a))*(x/q)
  have h₀ : 0 < 144*(d:ℝ)*q := by positivity
  have hf (a) (ha : 144*d*q ≤ a) : HasDerivAt F (f a) a := by
    have hp := h₀.trans_le ha
    exact (loss_rate (fun E he => (hb E he).1) hp W).sub
      ((primitive_rate hp (d*q)).mul_const (x/q))
  have hm : MonotoneOn F (Set.Icc (144*d*q) t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=f) (convex_Icc _ _)
    · exact fun a ha => (hf a ha.1).continuousAt.continuousWithinAt
    · exact fun a ha => (hf a (interior_subset ha).1).hasDerivWithinAt
    · exact fun a ha => sub_nonneg.mpr (derivative hb hg hd hq
        (interior_subset ha).1 ((interior_subset ha).2.trans hu) hx hh)
  have h := hm (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have he := difference (h₀.trans_le ht) (show 0 < d*q by positivity)
  rw [←mul_assoc] at he
  rw [←he]
  unfold F at h
  linarith only [h,loss_positive_base hb h₀.le]

end
end Flagship.Containers.Routing.Traces

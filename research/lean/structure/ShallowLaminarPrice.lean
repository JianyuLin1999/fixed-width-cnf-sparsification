import ShallowLaminarCurve

/-!
# Avoidance at four times the price for all laminar traces
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem Laminar.integral (hb : Based H W) (hl : Laminar H)
    (hq : 0 < q) (ht : 2*q < t) (hu : t ≤ 1) :
    (lin q t - lin q (2*q))*(Half.τ q H / q) ≤ loss (odds t) H W := by
  let x := Half.τ q H / q
  let F (a : ℝ) := loss (odds a) H W - lin q a*x
  let g (a : ℝ) := instant H W a - (a-2*q)/(a-5*q/4)*x
  have hf (a) (ha : 2*q ≤ a) : HasDerivAt F (g a) a :=
    (loss_rate (fun E he => (hb E he).1) (by linarith : 0 < a) W).sub
      ((lin_rate hq ha).mul_const x)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope F g ht
    (fun a h => (hf _ h.1).continuousAt.continuousWithinAt) (fun a h => hf _ h.1.le)
  have hh : 0 ≤ g a := sub_nonneg.mpr (comparison hb (by linarith [ha.1]) hq
    (div_pos (sub_pos.mpr ha.1) (by linarith [ha.1])) (hl.check hb hq ha.1 (ha.2.le.trans hu)))
  rw [he,le_div_iff₀ (sub_pos.mpr ht),zero_mul] at hh
  unfold F x at hh
  linarith only [hh,loss_positive_base hb (by positivity : 0 ≤ 2*q)]

theorem Laminar.price (hb : Based H W) (hl : Laminar (trim H))
    (hq : 0 < q) (ht : 4*q ≤ t) (hu : t ≤ 1) :
    Pays H W q t (t/(4*q)) := by
  have hp : 0 < t := by linarith
  refine Degree.extend hb hp.le (trim_subset _) (trim_cover _) ?_
  have hm : Based (trim H) W := fun E he => hb E (trim_subset _ he)
  obtain ⟨G,hc,hg,_⟩ := Half.optimal hm q
  refine ⟨G,hc,?_⟩
  rw [hg]
  have hh := mul_le_mul_of_nonneg_right (lin_floor hq ht)
    (div_nonneg (Half.cost_nn hm hq.le) hq.le)
  refine (le_of_eq ?_).trans (hh.trans (hl.integral hm hq (by linarith) hu))
  ring

theorem Laminar.avoidance (hb : Based H W) (hl : Laminar (trim H))
    (hq : 0 < q) (ht : 4*q ≤ t) (hu : t ≤ 1) (hh : Heavy q x H) :
    coin W t (okay H) ≤ Real.exp (-(t*x/(4*q))) := by
  have hp : 0 < t := by linarith
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le hu (hl.price hb hq ht hu)
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hh _ hg) (by positivity)

end
end Flagship.Containers.Routing.Traces

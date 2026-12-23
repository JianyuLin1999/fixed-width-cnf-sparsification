import ShallowIntegral

/-!
# The high-intensity bound in probability units
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem logarithmic (hb : Based H W) (hd : 0 < d) (hg : LinearPairs (trim H) d)
    (hq : 0 < q) (ht : 144*d*q ≤ t) (hu : t ≤ 1) :
    Pays H W q t (saving (d*q) t / q) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine Degree.extend hb hp.le (trim_subset _) (trim_cover _) ?_
  have hm : Based (trim H) W := fun E he => hb E (trim_subset _ he)
  obtain ⟨G,hc,he,hh⟩ := Half.optimal hm q
  refine ⟨G,hc,?_⟩
  rw [he,div_mul_eq_mul_div,mul_div_assoc]
  exact integrated hm hg hd hq ht hu (Half.cost_nn hm hq.le) hh

theorem accurate (hb : Based H W) (hd : 0 < d) (hg : LinearPairs (trim H) d)
    (hq : 0 < q) (ht : 144*d*q ≤ t) (hu : t ≤ 1) :
    coin W t (okay H) ≤ Real.exp (-(saving (d*q) t / q * Half.τ q H)) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  by_cases hs : 0 ≤ saving (d*q) t
  · obtain ⟨G,hc,hm⟩ := Pivotal.prob hb hp.le hu (logarithmic hb hd hg hq ht hu)
    exact hm.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Half.lower hb q G hc) (by positivity))))
  have hn := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (le_of_not_ge hs) hq.le) (Half.cost_nn hb hq.le)
  have h : coin W t (okay H) ≤ coin W t (fun _ => 1) :=
    Sprinkle.coin_mono hp.le hu (fun X _ => by unfold okay; split <;> norm_num)
  rw [Sprinkle.coin_fixed] at h
  exact h.trans (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hn))

end
end Flagship.Containers.Routing.Traces

import DegreeFew

/-!
# The density hypothesis at the edge-count threshold
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Decision
variable {V : Type*} [DecidableEq V] {H G L : Graph V} {W B X S E T C A : Finset V}
variable {P : Finset V → Prop} {q a b δ K D : ℝ} {m : ℕ}

theorem density_budget (hb : Based H W) (hm : 0 < m)
    (hq : 0 < q) (ha : 3*(m:ℝ)*q ≤ a) (hu : a ≤ 1)
    (hc : q^m*(longEdges H m).card ≤ δ*W.card)
    (hh : Heavy q (4*δ*q*W.card) H) :
    coin W a (okay H) ≤ Real.exp (-(δ*a*W.card)) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have ht : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨G,hg,h⟩ := additive hb hm hq (by nlinarith) ha
  have hs : 3*δ*q*W.card ≤ 3*q/a * loss (odds a) H W := by
    linarith only [hh _ hg,h,mul_le_mul_of_nonneg_right hc hq.le]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hs
  refine (probability_bound hp.le hu hb).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  exact le_of_mul_le_mul_left (by linarith only [hs]) (show 0 < 3*q by positivity)

theorem few_density (hb : Based H W) (hm : 0 < m) (hf : Few H W m)
    (hq : 0 < q) (hd : q ≤ δ) (ha : 4*(m:ℝ)*q ≤ a) (hu : a ≤ 1)
    (hh : Heavy q (4*δ*q*W.card) H) :
    coin W a (okay H) ≤ Real.exp (-(δ*a*W.card)) := by
  have ht : 3*(m:ℝ)*q ≤ a := by linarith [show 0 ≤ (m:ℝ)*q by positivity]
  exact density_budget hb hm hq ht hu
    ((hf.budget hm hq (ha.trans hu)).trans (mul_le_mul_of_nonneg_right hd (by positivity))) hh

end
end Flagship.Containers.Routing.Degree

import DegreeBound

/-!
# Avoidance without a restriction on the number of vertices or total cover cost
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
open Shadow
variable {V : Type*} [DecidableEq V] {H A B G : Graph V} {W X S E : Finset V} {v : V}
variable {f : Finset V → ℝ} {q a u b c x δ : ℝ} {m d r : ℕ}

theorem tail (hb : Based H W) (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (ha : 4*(m:ℝ)*q ≤ a) (ha' : a ≤ 1) (hh : Heavy q x H) :
    coin W a (okay H) ≤ Real.exp (-(a*x/(4*q))) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le ha' (minimal hb hm hd hq ha ha')
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hh _ hg) (by positivity)

theorem density (hb : Based H W) (hm : 0 < m) (hd : Bounded (trim H) (m^m))
    (hq : 0 < q) (ha : 4*(m:ℝ)*q ≤ a) (ha' : a ≤ 1)
    (hh : Heavy q (4*δ*q*W.card) H) :
    coin W a (okay H) ≤ Real.exp (-(δ*a*W.card)) := by
  refine (tail hb hm hd hq ha ha' hh).trans_eq ?_
  congr 2
  field_simp

end
end Flagship.Containers.Routing.Degree

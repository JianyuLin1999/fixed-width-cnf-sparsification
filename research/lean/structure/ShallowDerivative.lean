import ShallowSeries

/-!
# A pointwise comparison with the derivative of log avoidance
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


def error (x : ℝ) := x + 10368*x^2

theorem precise (hb : Based H W) (hg : LinearPairs H d) (hd : 0 < d)
    (hq : 0 < q) (ha : 144*d*q ≤ a) (hu : a ≤ 1) (Z : Finset V) :
    kernel H q (odds a) (core H Z) ≤ q*(1+error (d*q/a))*(core H Z).card := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hw : a ≤ odds a := by unfold odds; linarith [Real.add_one_le_exp a]
  have hc : 72*d*(q/a) ≤ 1/2 := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith
  by_cases h : (core H Z).Nonempty
  · obtain ⟨E,he,hs⟩ := under_edge h
    refine (reduced hb hq.le hp hu hw _).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (two_terms hg hd he hs (by positivity) hc) hq.le)).trans_eq ?_
    unfold error
    ring
  simp [kernel,not_nonempty_iff_eq_empty.mp h]

theorem reciprocal (hx : 0 ≤ x) (hq : 0 < q) (hy : 0 ≤ y)
    (hh : x ≤ q*(1+error y)*b) : (1-error y)*(x/q) ≤ b := by
  have hp : 0 ≤ error y := by unfold error; positivity
  apply le_of_mul_le_mul_left _ (show 0 < q*(1+error y) by positivity)
  refine le_trans ?_ hh
  have he : q*(1+error y)*((1-error y)*(x/q)) = x - (error y)^2*x := by
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem derivative (hb : Based H W) (hg : LinearPairs H d) (hd : 0 < d)
    (hq : 0 < q) (ha : 144*d*q ≤ a) (hu : a ≤ 1) (hx : 0 ≤ x)
    (hh : Heavy q x H) :
    (1-error (d*q/a))*(x/q) ≤ instant H W a := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨G,hc,hr⟩ := local_price hb hq.le hp
    (fun Z _ => precise hb hg hd hq ha hu Z)
  exact reciprocal hx hq (by positivity) ((hh _ hc).trans hr)

end
end Flagship.Containers.Routing.Traces

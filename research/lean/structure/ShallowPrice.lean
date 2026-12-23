import ShallowLayers

/-!
# Arbitrary total cost and asymptotic coefficient one
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem estimate (hb : Based H W) (hg : Growth H D) (hd : 0 ≤ D)
    (hq : 0 < q) (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 < x) (hx' : x < 1)
    (hp : 3*D*q ≤ x^2*t) (ha : x*t ≤ a) (Z : Finset V) :
    kernel H q (odds a) (core H Z) ≤ q/(1-x) * (core H Z).card := by
  by_cases h : (core H Z).Nonempty
  · obtain ⟨E,he,hs⟩ := under_edge h
    have hw : x*t ≤ odds a := ha.trans (by unfold odds; linarith [Real.add_one_le_exp a])
    have h₁ : x*t ≤ 1 := mul_le_one₀ hx'.le ht.le ht'
    have h₂ : D*(3*q/(x*t)) ≤ x := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    refine (envelope hb hq.le (mul_pos hx ht) h₁ hw _).trans
      ((mul_le_mul_of_nonneg_left (series hg he hs (by positivity) hx.le hx' hd h₂)
      hq.le).trans_eq ?_)
    ring
  have he := not_nonempty_iff_eq_empty.mp h
  simp [kernel,he]

theorem price (hb : Based H W) (hg : Growth H D) (hd : 0 ≤ D)
    (hq : 0 < q) (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 < x) (hx' : x < 1)
    (hp : 3*D*q ≤ x^2*t) :
    Pays H W q t ((1-x)^2*t/q) := by
  have h₀ := sub_pos.mpr hx'
  have hu : x*t < t := mul_lt_of_lt_one_left ht hx'
  obtain ⟨G,hc,hm⟩ := interval_price (c:=q/(1-x)) hb hq.le (mul_pos hx ht) hu
    (fun _ ha _ Z _ => estimate hb hg hd hq ht ht' hx hx' hp ha Z)
  refine ⟨G,hc,le_of_mul_le_mul_left ?_ (div_pos hq h₀)⟩
  have he : q/(1-x)*((1-x)^2*t/q*bill q G) = (t-x*t)*bill q G := by
    field_simp
  rw [he]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (loss_positive_base hb (mul_pos hx ht).le)) (div_pos hq h₀).le)

theorem quarter (hb : Based H W) (hg : Growth H D) (hd : 0 < D)
    (hq : 0 < q) (ht : 12*D*q ≤ t) (ht' : t ≤ 1) :
    Pays H W q t (t/(4*q)) := by
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [show t/(4*q) = (1-1/2)^2*t/q by ring]
  exact price hb hg hd.le hq hp ht' (by norm_num) (by norm_num) (by linarith)

end
end Flagship.Containers.Routing.Traces

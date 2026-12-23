import ShallowHeredity

/-!
# Avoidance and local containers from edgewise bounds on traces
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem tail (hb : Based H W) (hd : 0 < D) (hg : Growth (trim H) D)
    (hq : 0 < q) (ha : 12*D*q ≤ a) (ha' : a ≤ 1) (hh : Heavy q x H) :
    coin W a (okay H) ≤ Real.exp (-(a*x/(4*q))) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le ha' (on_minimum hb hg hd hq ha ha')
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hh _ hg) (by positivity)

theorem density (hb : Based H W) (hd : 0 < D) (hg : Growth (trim H) D)
    (hq : 0 < q) (ha : 12*D*q ≤ a) (ha' : a ≤ 1)
    (hh : Heavy q (4*δ*q*W.card) H) :
    coin W a (okay H) ≤ Real.exp (-(δ*a*W.card)) := by
  refine (tail hb hd hg hq ha ha' hh).trans_eq ?_
  congr 2
  field_simp

theorem local_maps (hd : 0 < D) (hg : Growth (trim H) D)
    (hq : 0 < q) (ha : 12*D*q ≤ 1) (hδ : δ < 4) (W : Finset V) :
    Decision.LocalMaps H W q δ (12*D*q) 4 := by
  have hp : 0 < 12*D*q := by positivity
  refine Decision.from_sections hp hq.le (by norm_num) hδ ?_ (Degree.rank H)
  intro S B _ _ hs hl
  have hb : Based (residual H S B) B := ranked.base (r:=H.sup Finset.card) (residual_ok hs (Degree.rank H))
  rw [odds_one,Real.log_exp] at hl
  obtain ⟨G,hg,h⟩ := on_minimum hb (carry hg S B) hd hq le_rfl ha
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ hp⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*q by positivity)).trans_eq (by ring))

theorem maps (hd : 0 < D) (hg : Growth (trim H) D)
    (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ < 4) (W : Finset V) :
    Maps H W q δ (48*D) := by
  rw [show (48:ℝ)*D = 4*(12*D) by ring]
  rcases le_or_gt (12*D*q) 1 with ha | ha
  · exact (local_maps hd hg hq ha hδ' W).maps (by positivity) hq hδ hδ'
  · exact trivial_maps hq.le hδ (by linarith) H W

end
end Flagship.Containers.Routing.Traces

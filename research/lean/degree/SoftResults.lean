import SoftHeredity

/-!
# Avoidance, exact local cells and fingerprints under a pair codegree bound
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

theorem avoidance (hb : Based H W) (hm : 0 < m) (hd : Pairs (trim H) m)
    (hq : 0 < q) (ha : 256*(m:ℝ)*q ≤ a) (ha' : a ≤ 1) (hh : Heavy q x H) :
    coin W a (okay H) ≤ Real.exp (-(a*x/(4*q))) := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le ha' (price hb hm hd hq ha ha')
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hh _ hg) (by positivity)

theorem density (hb : Based H W) (hm : 0 < m) (hd : Pairs (trim H) m)
    (hq : 0 < q) (ha : 256*(m:ℝ)*q ≤ a) (ha' : a ≤ 1)
    (hh : Heavy q (4*δ*q*W.card) H) :
    coin W a (okay H) ≤ Real.exp (-(δ*a*W.card)) := by
  refine (avoidance hb hm hd hq ha ha' hh).trans_eq ?_
  congr 2
  field_simp

theorem cells (hm : 0 < m) (hd : Pairs (trim H) m)
    (hq : 0 < q) (ha : 256*(m:ℝ)*q ≤ 1) (hδ : δ < 4) (W : Finset V) :
    Decision.LocalMaps H W q δ (256*m*q) 4 := by
  have hp : 0 < 256*(m:ℝ)*q := by positivity
  refine Decision.from_sections hp hq.le (by norm_num) hδ ?_ (Degree.rank H)
  intro S B _ _ hs hl
  have hb : Based (residual H S B) B := ranked.base (r:=H.sup Finset.card) (residual_ok hs (Degree.rank H))
  rw [odds_one,Real.log_exp] at hl
  obtain ⟨G,hg,h⟩ := price hb hm (hd.section S B) hq le_rfl ha
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ hp⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hl (show 0 ≤ 4*q by positivity)).trans_eq (by ring))

theorem fingerprints (hm : 0 < m) (hd : Pairs (trim H) m)
    (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ < 4) (W : Finset V) :
    Maps H W q δ (1024*m) := by
  rw [show (1024:ℝ)*m = 4*(256*(m:ℝ)) by ring]
  rcases le_or_gt (256*(m:ℝ)*q) 1 with ha | ha
  · exact (cells hm hd hq ha hδ' W).maps (by positivity) hq hδ hδ'
  · exact trivial_maps hq.le hδ (by linarith) H W

end
end Flagship.Containers.Routing.Soft

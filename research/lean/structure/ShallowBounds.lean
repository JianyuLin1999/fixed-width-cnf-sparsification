import ShallowMaps
import ShallowExpansion

/-!
# Avoidance and fingerprints with only a two-point trace hypothesis
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem tuned (hb : Based H W) (hd : 0 < d) (hg : LinearPairs (trim H) d)
    (hq : 0 < q) (ha : 72*d*q ≤ y^2*a) (ha' : a ≤ 1)
    (hy : 0 < y) (hy' : y < 1) (hh : Heavy q x H) :
    coin W a (okay H) ≤ Real.exp (-((1-y)^2*a/q*x)) := by
  have hp : 0 < a := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) ha) (sq_nonneg _)
  have ht := price (H:=trim H) (W:=W) (fun E he => hb E (trim_subset _ he))
    (expansion hg hd) (by positivity) hq hp ha' hy hy' (by linarith)
  obtain ⟨G,hg,h⟩ := Pivotal.prob hb hp.le ha'
    (Degree.extend hb hp.le (trim_subset _) (trim_cover _) ht)
  exact h.trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (hh _ hg) (by positivity))))

theorem avoidance (hb : Based H W) (hd : 0 < d) (hg : LinearPairs (trim H) d)
    (hq : 0 < q) (ha : 288*d*q ≤ a) (ha' : a ≤ 1) (hh : Heavy q x H) :
    coin W a (okay H) ≤ Real.exp (-(a*x/(4*q))) :=
  tail hb (by positivity) (expansion hg hd) hq (by linarith) ha' hh

theorem cells (hd : 0 < d) (hg : LinearPairs (trim H) d)
    (hq : 0 < q) (ha : 288*d*q ≤ 1) (hδ : δ < 4) (W : Finset V) :
    Decision.LocalMaps H W q δ (288*d*q) 4 := by
  rw [show 288*d*q = 12*(24*d)*q by ring]
  exact local_maps (by positivity) (expansion hg hd) hq (by linarith) hδ W

theorem fingerprints (hd : 0 < d) (hg : LinearPairs (trim H) d)
    (hq : 0 < q) (hδ : 0 < δ) (hδ' : δ < 4) (W : Finset V) :
    Maps H W q δ (1152*d) := by
  rw [show 1152*(d:ℝ) = 48*(24*d) by ring]
  exact maps (by positivity) (expansion hg hd) hq hδ hδ' W

end
end Flagship.Containers.Routing.Traces

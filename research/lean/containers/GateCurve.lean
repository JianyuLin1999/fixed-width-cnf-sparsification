import GateProduct

/-!
# The exact coefficient furnished by a product of r choices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

def rateCurve (r : ℕ) (t : ℝ) : ℝ := -Real.log (1-(chance t)^r)

theorem rate_domain (hr : 0 < r) (ht : 0 ≤ t) : 0 < 1-(chance t)^r :=
  sub_pos.mpr (pow_lt_one₀ (chance_nn ht) (chance_top t) hr.ne')

theorem rate_chance (hr : 0 < r) (ht : 0 ≤ t) :
    chance (rateCurve r t) = (chance t)^r := by
  rw [chance,rateCurve,neg_neg,Real.exp_log (rate_domain hr ht),sub_sub_cancel]

theorem rate_nn (hr : 0 < r) (ht : 0 ≤ t) : 0 ≤ rateCurve r t :=
  neg_nonneg.mpr (Real.log_nonpos (rate_domain hr ht).le
    (sub_le_self _ (pow_nonneg (chance_nn ht) _)))

theorem rate_anti (hr : 0 < r) (hk : r ≤ k) (ht : 0 ≤ t) :
    rateCurve k t ≤ rateCurve r t := by
  exact neg_le_neg (Real.log_le_log (rate_domain hr ht)
    (sub_le_sub_left (pow_le_pow_of_le_one (chance_nn ht) (chance_top t).le hk) _))

theorem rate_leaf (t : ℝ) : rateCurve 1 t = t := by
  rw [rateCurve,pow_one,chance,sub_sub_cancel,Real.log_exp,neg_neg]

theorem rate_add (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) :
    chance (rateCurve (r+s) t) = chance (rateCurve r t) * chance (rateCurve s t) := by
  rw [rate_chance (by omega : 0 < r+s) ht,rate_chance hr ht,rate_chance hs ht,pow_add]

theorem rate_merge (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ x) (hw : z ≤ y) (hp : z ≤ x*y) :
    chance (rateCurve (r+s) t * z) ≤
      chance (rateCurve r t * x) * chance (rateCurve s t * y) := by
  have h := rate_add hr hs ht
  have hc := rate_nn (by omega : 0 < r+s) ht
  rcases le_total x 1 with hx'|hx'
  · rcases le_total y 1 with hy'|hy'
    · exact (chance_increasing (mul_le_mul_of_nonneg_left hp hc)).trans
        (scale_small hx hx' hy hy' (rate_nn hr ht) (rate_nn hs ht) h)
    exact (chance_increasing (mul_le_mul_of_nonneg_left (le_min hz hw) hc)).trans
      (scale_mixed hx hy' (rate_nn hr ht) (rate_nn hs ht) h)
  rw [mul_comm (chance (rateCurve r t * x))]
  rw [mul_comm] at h
  exact (chance_increasing (mul_le_mul_of_nonneg_left (le_min hw hz) hc)).trans
    (scale_mixed hy hx' (rate_nn hs ht) (rate_nn hr ht) h)



end
end Flagship.Containers.Routing

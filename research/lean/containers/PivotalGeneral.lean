import PivotalTrade

/-!
# A sublinear comparison in the setting of Campos and Samotij, Question 7.1
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

/-- For every positive tuning parameter x the comparison holds at
    K = (r + exp x - 1)/x. Covers use nonempty sets (the family may be empty). -/
theorem bounded_price (hr : ranked H W r) (hr' : 0 < r) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 < x) (hq : 0 < q) (hk : (r+Real.exp x-1)*q ≤ x*p) :
    ∃ G, Covers G H ∧ coin W p (okay H) ≤ Real.exp (-bill q G) := by
  have h := prob (fun E he => ⟨(hr E he).1,(hr E he).2.1⟩) hp.le hp'
    (trade hr hr' hq hx (c:=1) (by norm_num) (by linarith))
  simpa using h

theorem sublinear (hr : ranked H W r) (hr' : 0 < r) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ G, Covers G H ∧ coin W p (okay H) ≤
      Real.exp (-bill (p*Real.log (1+r)/(2*r)) G) := by
  have h : 1 < 1+(r:ℝ) := by simp [hr']
  have hx := Real.log_pos h
  refine bounded_price hr hr' hp hp' hx (by positivity) ?_
  rw [Real.exp_log (by linarith)]
  field_simp
  linarith

theorem unit_bound (hr : ranked H W r) (hr' : 0 < r) (hq : 0 < q)
    (hp : 2*r*q ≤ p) :
    Pays H W q p (p/(4*q)) := by
  have hp' := lt_of_lt_of_le (by positivity : 0 < 2*(r:ℝ)*q) hp
  refine trade hr hr' hq (show (0:ℝ) < 1 by exact one_pos) (by positivity) ?_
  rw [add_mul,mul_right_comm (p/(4*q)),show p/(4*q)*q = p/4 by field_simp]
  nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hp'.le]

theorem unit_tail (hr : ranked H W r) (hr' : 0 < r) (hq : 0 < q)
    (hp : 2*r*q ≤ p) (hp' : p ≤ 1) (hy : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  have hp₀ := lt_of_lt_of_le (by positivity : 0 < 2*(r:ℝ)*q) hp
  obtain ⟨G,hg,hu⟩ := prob (fun E he => ⟨(hr E he).1,(hr E he).2.1⟩) hp₀.le hp'
    (unit_bound hr hr' hq hp)
  refine hu.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hy G hg) (by positivity)

end Pivotal

end
end Flagship.Containers.Routing

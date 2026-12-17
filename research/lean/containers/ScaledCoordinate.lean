import ExchangePrice

/-!
# An exponential comparison with arbitrary intensity ratio
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem scaled_exp (ha : 0 ≤ a) (hz : 0 ≤ x) (hx : x ≤ b) :
    1 + Real.exp (-((b+1)*a)) * (Real.exp x-1) ≤ Real.exp (Real.exp (-a) * x) := by
  let s := Real.exp (-a)
  have hp : 0 ≤ s := (Real.exp_pos _).le
  have h₁ : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hl : 1-s ≤ a := by dsimp [s]; linarith [Real.add_one_le_exp (-a)]
  have hc := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ 0) hp
    (sub_nonneg.mpr h₁) (show s+(1-s)=1 by ring)
  simp only [smul_eq_mul,mul_neg,mul_zero,add_zero,Real.exp_zero,mul_one] at hc
  have hd : s * (1-Real.exp (-x)) ≤ 1-Real.exp (-(s*x)) := by linarith
  have he : Real.exp (-((b+1)*a) + x) ≤ s * Real.exp (s*x) := by
    unfold s at *
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hl hz,mul_le_mul_of_nonneg_right hx ha]
  have hn := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  have ht := (mul_le_mul_of_nonneg_right he hn).trans_eq
    (show s * Real.exp (s*x) * (1-Real.exp (-x)) =
       Real.exp (s*x) * (s * (1-Real.exp (-x))) by ring)
  have hu := ht.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
  rw [mul_sub,mul_one,←Real.exp_add,add_neg_cancel_right,Real.exp_add,
    mul_sub,mul_one,←Real.exp_add (s*x),add_neg_cancel,Real.exp_zero] at hu
  change 1 + _ ≤ Real.exp (s*x)
  linarith

theorem scaled_coordinate (ha : 0 ≤ a) (hb : 0 ≤ b) (hxy : x ≤ y) (hd : y ≤ x+1) :
    (1-chance ((b+1)*a))*Real.exp (-(b*x)) + chance ((b+1)*a)*Real.exp (-(b*y)) ≤
    Real.exp (-(b*((1-chance a)*x + chance a*y))) := by
  have h := scaled_exp ha (mul_nonneg hb (sub_nonneg.mpr hxy))
    (show b*(y-x) ≤ b by nlinarith)
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(b*y))).le
  rw [mul_add,mul_one,mul_left_comm _ (Real.exp (-((b+1)*a))),mul_sub,←Real.exp_add,
    show -(b*y)+b*(y-x) = -(b*x) by ring,mul_one,←Real.exp_add] at hh
  rw [chance,chance,show -(b*((1-(1-Real.exp (-a)))*x+(1-Real.exp (-a))*y)) =
    -(b*y)+Real.exp (-a)*(b*(y-x)) by ring]
  linarith



end
end Flagship.Containers.Routing

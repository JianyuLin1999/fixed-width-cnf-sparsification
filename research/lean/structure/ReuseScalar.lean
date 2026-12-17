import ReuseScale

/-!
# Two estimates for choosing a branch
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

theorem widen (hi : 0 < i) (hir : i ≤ r) (hx : 1/2 ≤ x) (t : ℝ) :
    Real.exp (-(slope t i * x)) ≤ ((i:ℝ)/r)*Real.exp (-(slope t r * x)) := by
  have hr := hi.trans_le hir
  have h₁ : 0 < (i:ℝ) := by positivity
  have h₂ : 0 < (r:ℝ) := by positivity
  have h₃ := Real.log_le_log h₁ (show (i:ℝ) ≤ r by exact_mod_cast hir)
  conv_rhs => lhs; rw [←Real.exp_log (div_pos h₁ h₂),Real.log_div h₁.ne' h₂.ne']
  rw [←Real.exp_add,Real.exp_le_exp]
  unfold slope
  nlinarith

theorem Scale.fork (h : Scale b t (i+j)) (hi : 0 < i) (hj : 0 < j)
    (hx : 1/(4*b) ≤ x) (hy : 1 ≤ y) (hxy : x ≤ y) :
    Real.exp (-(slope t i * x)) + Real.exp (-(slope t j * y)) ≤
    Real.exp (-(slope t (i+j) * x)) := by
  have hi' : i ≤ i+j := by omega
  have hj' : j ≤ i+j := by omega
  have ht := h.time
  have hb := h.pos
  have hr : 0 < i+j := by omega
  have hs := (h.reduce hj hj').lower
  by_cases he : 1/2 ≤ x
  · have hy' : Real.exp (-(slope t j * y)) ≤ Real.exp (-(slope t j * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy (by linarith)))
    refine (add_le_add (widen hi hi' he t) (hy'.trans (widen hj hj' he t))).trans ?_
    rw [←add_mul,←add_div,←Nat.cast_add,div_self (by positivity),one_mul]
  have hv : 0 < b := by linarith
  have hx0 := (show 0 < 1/(4*b) by positivity).trans_le hx
  have hgap := slope_gap hi (by omega : i < i+j) t
  have hp := mul_le_mul hgap hx (by positivity) (sub_nonneg.mpr (slope_mono hi hi' _))
  have hs' : Real.exp (-(t/8)) ≤ 4*(1/((i+j:ℕ):ℝ))*(1/(4*b)) := by
    have hm : b*((i+j:ℕ):ℝ) ≤ Real.exp (t/8) := by
      nlinarith [h.slack,show 0 < b*((i+j:ℕ):ℝ) by positivity]
    rw [Real.exp_neg]
    field_simp
    linarith
  have hs'' : Real.exp (-(t/8)) ≤ (slope t i - slope t (i+j))*x := hs'.trans hp
  have hl : -(slope t j * y) ≤ -(slope t i * x) + (-(t/8)) := by
    have hx' := mul_le_mul_of_nonneg_right (slope_upper hi t) hx0.le
    have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ slope t j by linarith)
    have hr' : 3*t/8 ≤ slope t j := by unfold slope; linarith [(h.reduce hj hj').depth]
    nlinarith
  calc
    _ ≤ Real.exp (-(slope t i * x)) +
        Real.exp (-(slope t i * x)) * Real.exp (-(t/8)) := by
      rw [←Real.exp_add]
      exact add_le_add le_rfl (Real.exp_le_exp.mpr hl)
    _ = Real.exp (-(slope t i * x)) * (Real.exp (-(t/8)) + 1) := by ring
    _ ≤ Real.exp (-(slope t i * x)) * Real.exp ((slope t i - slope t (i+j))*x) :=
      mul_le_mul_of_nonneg_left ((add_le_add hs'' le_rfl).trans (Real.add_one_le_exp _))
        (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end
end Flagship.Containers.Routing.Reused

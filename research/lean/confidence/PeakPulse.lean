import PeakPlain

/-!
# A second exponential term and a uniform tail allowance
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem Late.product (h : Late r t ζ) :
    t ≤ ((1-3/2*ζ^2)*t)*(1+ζ^2)^2 ∧
    (1-3/2*ζ^2)*t*(1+ζ^2) ≤ (1-ζ^10/8)*t := by
  have hz := h.pos
  have he := h.small_pow (i:=2) (by decide)
  have h₁ : ζ^4 ≤ ζ^2/64 := by
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ζ)]
  have h₂ : ζ^6 ≤ ζ^4/64 := by
    linarith [mul_le_mul_of_nonneg_right he (pow_pos hz 4).le]
  have hh := pow_le_pow_of_le_one hz.le h.unit (show 2 ≤ 10 by decide)
  constructor
  · rw [mul_right_comm (1-3/2*ζ^2)]
    exact le_mul_of_one_le_left h.tp.le (by linarith [sq_nonneg ζ])
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ζ,pow_pos hz 4]) h.tp.le

theorem pulsed (h : Late r t ζ) (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) :
    survive H W w t ≤ Real.exp (-(t*T)) + Real.exp (-((1-3/2*ζ^2)*t)) := by
  have hb : 1 ≤ 1+ζ^2 := le_add_of_nonneg_right (sq_nonneg ζ)
  exact amplify hr hw hc h.tp.le hb h.product.1
    (pulse h hw W hb (by linarith [h.small_pow (i:=2) (by decide)]) h.product.2)

theorem Late.tiny_exp (h : Late r t ζ) (hx : t*ζ^9 ≤ x) :
    Real.exp (-x) ≤ ζ^3 := by
  have hz := h.pos
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hx' := hx.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))
  have hr := h.horizon (i:=12) (by decide)
  linarith [mul_le_mul_of_nonneg_right hx' (pow_pos hz 3).le, Nat.cast_nonneg (α:=ℝ) r]

theorem Late.decay (h : Late r t ζ) (hx : x+t*ζ^9 ≤ y) :
    Real.exp (-y) ≤ ζ^3 * Real.exp (-x) := by
  have he := h.tiny_exp (x:=y-x) (by linarith)
  rw [show -y=-(y-x)+ -x by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

end
end Flagship.Containers.Routing.Precision

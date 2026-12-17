import PeakIntegral

/-!
# Few singleton sites force a rate strictly above the target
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

theorem room (hz : 0 < z) (hz' : z ≤ 1) (ha : 0 ≤ α) (hT : 1/2 ≤ T) :
    (1+z/32-α)*((1+z/4)*T) ≤ T*(1-α+z)-z/16 := by
  have hp : 0 < T := by linarith
  have hh : (1+z/32-α)*(1+z/4) ≤ 1-α+z/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_right hT hz.le]

theorem small_sites (h : Late r t ζ) (hr : ranked H W i) (hi : i ≤ r)
    (hw : ∀ v, 0 < w v) (hg : Best H W w α G) (ha : 0 ≤ α)
    (hu : α ≤ ζ^9) (hc : Costly H w (T*(1-α+ζ^10))) (hT : 1/2 ≤ T)
    (hs : (∑ v ∈ sites G W, w v) ≤ ζ/16) :
    survive H W w t ≤ Real.exp (-(t*T)) := by
  have ht := h.tp
  have hz := h.pos
  have hp : 0 < T := by linarith
  have hz' : ζ^10 ≤ 1 := pow_le_one₀ hz.le h.unit
  have hh : (1+ζ^10/32-α)*((1+ζ^10/4)*T) ≤ adjusted W w α G := by
    refine (room (pow_pos hz _) hz' ha hT).trans (sub_le_sub (hc G (to_hits hg.1)) ?_)
    exact (mul_le_mul_of_nonneg_left hs ha).trans
      ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ζ/16)).trans_eq (by ring))
  refine (integral_price h hr hi hw hg (by linarith [h.small_pow (i:=9) (by decide)])
    (by linarith : t/2 ≤ t) (by positivity) hh).trans ?_
  apply Real.exp_le_exp.mpr
  have hn : 1 ≤ (1-ζ^10/32)*(1+ζ^10/4) := by
    linarith [mul_le_mul_of_nonneg_left hz' (pow_pos hz 10).le, pow_pos hz 10]
  linarith [mul_le_mul_of_nonneg_right hn (mul_pos ht hp).le]

end
end Flagship.Containers.Routing.Precision

import PeakSecondary

/-!
# A rank-uniform two-term upper bound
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

theorem Late.second_factor (h : Late (i+1) t ζ) (he : t*α = ζ^3) :
    ζ^3*Real.exp (-t)+i*(1+8*ζ^2)*Real.exp (-(t*(1-α))) ≤
      (i+10*ζ)*Real.exp (-t) := by
  have hz := h.pos
  have hh := h.small_pow (i:=3) (by decide)
  have hm := chord (pow_pos hz 3).le (by linarith)
  have hx : (1+8*ζ^2)*Real.exp (ζ^3) ≤ 1+9*ζ^2 := by
    have hu : 1+8*ζ^2 ≤ 2 := by linarith [h.small_pow (i:=2) (by decide)]
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+8*ζ^2 by positivity),
      mul_le_mul_of_nonneg_right hu (pow_pos hz 3).le,
      mul_le_mul_of_nonneg_right h.small (sq_nonneg ζ),sq_nonneg ζ]
  have hy : ζ^3+i*(1+8*ζ^2)*Real.exp (ζ^3) ≤ i+10*ζ := by
    have hl : ζ^3 ≤ ζ^1 := pow_le_pow_of_le_one hz.le h.unit (by decide)
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) i),
      mul_le_mul_of_nonneg_right (h.rbound (Nat.le_succ _)) hz.le]
  rw [show -(t*(1-α)) = ζ^3+-t by linarith,Real.exp_add,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le

theorem two_terms (h : Late (i+1) t ζ) (hr : ranked H W (i+1)) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hT : ζ ≤ T) (hu : T ≤ 1-2*ζ^2) :
    survive H W w t ≤ Real.exp (-(t*T)) + (i+10*ζ)*Real.exp (-t) := by
  have hz := h.pos
  let α := ζ^3 / t
  have he : t*α = ζ^3 := mul_div_cancel₀ _ h.tp.ne'
  obtain ⟨G,hg⟩ := minimize hr.base w α
  rcases le_total (∑ v ∈ sites G W, w v) (ζ/16) with hs|hs
  · exact (light_sites h hr hw hc hT hu hg he hs).trans (le_add_of_nonneg_right (by positivity))
  have ha := heavy_sites h hr hw hc hg he hs
  rw [add_assoc] at ha
  exact ha.trans (add_le_add le_rfl (h.second_factor he))

theorem second_order (h : Late (i+1) t ζ) (hr : ranked H W (i+1)) (hw : ∀ v, 0 < w v)
    (hc : Costly H w (1/2)) :
    survive H W w t ≤ Real.exp (-(t/2)) + (i+10*ζ)*Real.exp (-t) := by
  rw [←mul_one_div]
  exact two_terms h hr hw hc (by linarith [h.small]) (by linarith [h.small_pow (i:=2) (by decide)])

end
end Flagship.Containers.Routing.Precision

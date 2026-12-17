import PeakLift

/-!
# When the optimum has few sites the leading exponential suffices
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

theorem rebate (ha : 0 < a) (hb : y+a ≤ b) (hx : 1 ≤ (x-(y+a))*a) :
    Real.exp (-b) + Real.exp (-x) ≤ Real.exp (-y) := by
  have he : Real.exp (-(x-(y+a))) ≤ a := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-(y+a))) ha.le]
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg hb)
  have h₂ := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(y+a))).le
  have h₃ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-(y+a))).le
  rw [←Real.exp_add,show -(x-(y+a)) + -(y+a) = -x by ring] at h₂
  rw [←Real.exp_add,show a + -(y+a) = -y by ring] at h₃
  linarith

theorem Late.discount (h : Late r t ζ) (he : t*α = ζ^3) :
    0 < α ∧ α ≤ ζ^2/4 ∧ α ≤ 1/2 := by
  have ha : 0 < α := pos_of_mul_pos_right (he.symm ▸ pow_pos h.pos 3) h.tp.le
  have hu : α ≤ ζ^2/4 := by
    apply le_of_mul_le_mul_left _ h.tp
    rw [he]
    linarith [mul_le_mul_of_nonneg_right h.day (sq_nonneg ζ),
      pow_le_pow_of_le_one h.pos.le h.unit (show 2 ≤ 3 by decide),sq_nonneg ζ]
  exact ⟨ha,hu, by linarith [h.small_pow (i:=2) (by decide)]⟩

theorem Late.gap (h : Late r t ζ) (hT : ζ ≤ T) (hu : T ≤ 1-2*ζ^2)
    (hs : s ≤ ζ/16) (he : t*α = ζ^3) :
    Real.exp (-(t*(1+α)*(T-α*s))) + Real.exp (-((1-3/2*ζ^2)*t)) ≤
      Real.exp (-(t*T)) := by
  have hz := h.pos
  have ht := h.tp
  obtain ⟨ha,_,ha'⟩ := h.discount he
  apply rebate (a:=ζ^4/2) (by positivity)
  · have hh : (1+α)*s ≤ ζ/2 := by
      linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+α by positivity),
        mul_le_mul_of_nonneg_right ha' hz.le]
    rw [mul_add t,he,mul_one]
    linarith [mul_le_mul_of_nonneg_left (show ζ/2 ≤ T-(1+α)*s by linarith) (pow_pos hz 3).le,
      congrArg (fun x : ℝ => x*s) he]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ht.le) (pow_pos hz 4).le
  have ha₀ := h.horizon (i:=6) (by decide)
  linarith [pow_le_one₀ hz.le h.unit (n:=8),Nat.cast_nonneg (α:=ℝ) r]

end
end Flagship.Containers.Routing.Precision

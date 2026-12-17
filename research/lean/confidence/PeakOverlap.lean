import PeakRounding

/-!
# The contribution from two or more missed parts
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

theorem independent_blocks (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (i : ℕ) :
    (1-a)*(1-b)^i ≤ 1-a-i*b + a*(i*b) + (i*b)^2/2 := by
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hb') (Real.one_sub_le_exp_neg b) i
  rw [←Real.exp_nat_mul,mul_neg] at hh
  have hu := hh.trans (quadratic (show 0 ≤ i*b by positivity))
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha'),mul_nonneg ha (sq_nonneg (i*b))]

theorem lower_scalar (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ δ) (i : ℕ) :
    (1-Real.exp (-(x+δ)))*(1-Real.exp (-(y+δ)))^i ≤
      1 - Real.exp (-x) - i*Real.exp (-y) + ((i:ℝ)+1)*δ +
      Real.exp (-x)*(i*Real.exp (-y)) + (i*Real.exp (-y))^2/2 := by
  have shift (u : ℝ) (hu : 0 ≤ u) :
      Real.exp (-(u+δ)) ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ Real.exp (-(u+δ))+δ := by
    constructor
    · apply Real.exp_le_exp.mpr; linarith
    rw [neg_add,Real.exp_add]
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg δ) (Real.exp_pos (-u)).le,
      mul_le_of_le_one_left hd (Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0))]
  obtain ⟨ha,ha'⟩ := shift x hx
  obtain ⟨hb,hb'⟩ := shift y hy
  apply le_trans (independent_blocks (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) i)
  have hj := Nat.cast_nonneg (α:=ℝ) i
  have hu := mul_le_mul_of_nonneg_left hb hj
  linarith [mul_le_mul_of_nonneg_left hb' hj,
    mul_le_mul ha hu (by positivity) (Real.exp_pos _).le,pow_le_pow_left₀ (by positivity) hu 2]

theorem Late.overlap (h : Late (i+1) t ζ) (hT : ζ ≤ T) :
    (1-Real.exp (-(t*T+ζ^3*Real.exp (-t))))*(1-Real.exp (-(t+ζ^3*Real.exp (-t))))^i ≤
      1 - (Real.exp (-(t*T)) + (i-3*ζ)*Real.exp (-t)) := by
  have hz := h.pos
  have ht := h.tp
  have hp : 0 ≤ T := hz.le.trans hT
  apply le_trans (lower_scalar (mul_nonneg ht.le hp) ht.le (by positivity) i)
  let B := Real.exp (-t)
  have hb : 0 < B := Real.exp_pos _
  have hj := h.rbound (Nat.le_succ _)
  have hh : ζ^9 ≤ ζ := by simpa using pow_le_pow_of_le_one hz.le h.unit (show 1 ≤ 9 by decide)
  have ha := h.tiny_exp (mul_le_mul_of_nonneg_left (hh.trans hT) ht.le)
  have hy : B ≤ ζ^3 := h.tiny_exp (mul_le_of_le_one_right ht.le h.low_nine.le)
  have hi := h.rank
  rw [Nat.cast_succ] at hi
  have h₀ := mul_le_mul_of_nonneg_right hi (show 0 ≤ ζ^2*B by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hj (show 0 ≤ ζ^2*B by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hy (show 0 ≤ (i:ℝ)^2*B by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2)
    (show 0 ≤ ζ*B by positivity)
  have h₄ := mul_le_mul_of_nonneg_right ha (show 0 ≤ i*B by positivity)
  unfold B at *
  linarith [mul_le_mul_of_nonneg_right h.unit (show 0 ≤ ζ*Real.exp (-t) by positivity),
    mul_pos hz (Real.exp_pos (-t))]

end
end Flagship.Containers.Routing.Precision

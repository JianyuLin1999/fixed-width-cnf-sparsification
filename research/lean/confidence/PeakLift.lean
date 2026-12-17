import PeakPartners

/-!
# Combining exponential tilting with the discounted price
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

theorem raise (hr : ranked H W k) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (ht : 0 ≤ t)
    (hb : 1 ≤ b) (hp : Envelope W w k t b x)
    (hg : Best H W w α G) (ha : 0 ≤ α) (hx : t*(1+α) ≤ x*b^2) :
    survive H W w t ≤
      Real.exp (-(t*(1+α)*(T-α*∑ v ∈ sites G W, w v))) + Real.exp (-x) := by
  obtain ⟨A,hA,ho⟩ := optimum hr.base (fun v => mul_pos (show 0 < b by linarith) (hw v))
  let S := sites A W
  let s := ∑ v ∈ S, w v
  let a := Fragments.price w (A \ singles S)
  have hh : T-α*∑ v ∈ sites G W, w v ≤ (1-α)*s+a := by
    have he := sum_sdiff (sites_sub A W) (f:=fun E => ∏ v ∈ E, w v)
    have hu := hc _ (to_hits hg.1)
    have hm := hg.2 A hA
    unfold adjusted at hm
    rw [←sites_price (sites A W)] at hm
    unfold s a S
    rw [←sites_price (sites A W)]
    unfold Fragments.price at *
    linarith
  apply le_trans (split_bound hr hw ht hb hp hA ho s rfl a rfl)
  rcases le_total (b^2*a) 1 with h|h
  · rw [min_eq_left h]
    apply add_le_add
    · rw [←Real.exp_add]
      have h₀ : 0 ≤ a := nn hw _
      have hs : 0 ≤ s := sum_nonneg fun v _ => (hw v).le
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ t*(1+α) by positivity),
        mul_le_mul_of_nonneg_right hx h₀, mul_nonneg (mul_nonneg ht hs) (sq_nonneg α)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)
  rw [min_eq_right h,mul_one,←add_mul,add_sub_cancel,one_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem Late.lift (h : Late r t ζ) (ha : α ≤ ζ^2/4) :
    t*(1+α) ≤ ((1-3/2*ζ^2)*t)*(1+ζ^2)^2 := by
  have hz := h.pos
  have he := h.small_pow (i:=2) (by decide)
  have h₁ : ζ^4 ≤ ζ^2/64 := by
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ζ)]
  have h₂ : ζ^6 ≤ ζ^4/64 := by
    linarith [mul_le_mul_of_nonneg_right he (pow_pos hz 4).le]
  rw [mul_comm (1-3/2*ζ^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ζ]) h.tp.le

end
end Flagship.Containers.Routing.Precision

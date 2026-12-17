import PeakSmall

/-!
# A uniform rate for every subfamily and weight profile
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

theorem plain (h : Late r t ζ) (hr : ranked H W i) (hi : i ≤ r)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hT : 0 ≤ T) (hu : t/2 ≤ u) :
    survive H W w u ≤ Real.exp (-((1-ζ^10/8)*u*T)) := by
  have ht := h.tp
  have hz := h.pos
  have hz' : ζ^10 ≤ 1 := pow_le_one₀ hz.le h.unit
  obtain ⟨G,hg⟩ := minimize hr.base w 0
  have hh : (1+ζ^10/32-0)*((1-ζ^10/32)*T) ≤ adjusted W w 0 G := by
    unfold adjusted
    rw [zero_mul,sub_zero,sub_zero,←mul_assoc]
    refine le_trans ?_ (hc G (to_hits hg.1))
    exact mul_le_of_le_one_left hT (by nlinarith [sq_nonneg (ζ^10)])
  have he : 0 ≤ 1-ζ^10/32 := by linarith
  refine (integral_price h hr hi hw hg zero_lt_one hu (mul_nonneg he hT) hh).trans ?_
  apply Real.exp_le_exp.mpr
  rw [←mul_assoc]
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ hT
  linarith [mul_le_mul_of_nonneg_right hu (pow_pos hz 10).le, mul_pos ht (pow_pos hz 20),mul_pos ht (pow_pos hz 10)]

theorem pulse (h : Late r t ζ) (hw : ∀ v, 0 < w v) (W : Finset V)
    (hb : 1 ≤ b) (hb' : b ≤ 2) (hx : x*b ≤ (1-ζ^10/8)*t) :
    Envelope W w r t b x := by
  have ht := h.tp
  have hp : 0 < b := by linarith
  have hu : t/2 ≤ t/b := by
    rw [le_div_iff₀ hp]; nlinarith
  intro U _ A hr y hy _ hc
  rw [←rescale U A w t hp]
  refine (plain h hr le_rfl (fun v => mul_pos hp (hw v)) hc hy hu).trans ?_
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_right _ hy
  rwa [←mul_div_assoc,le_div_iff₀ hp]

end
end Flagship.Containers.Routing.Precision

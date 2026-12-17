import PeakSplit

/-!
# Exponential savings and a high time estimate for each link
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

theorem Late.low (h : Late r t ζ) : ζ^3 < 1 :=
  pow_lt_one₀ h.pos.le (by linarith [h.small]) (by decide)

theorem Late.low_nine (h : Late r t ζ) : ζ^9 < 1 :=
  pow_lt_one₀ h.pos.le (by linarith [h.small]) (by decide)

theorem Late.saving (h : Late r t ζ) (hs : ζ/16 ≤ s) :
    Real.exp (ζ^3*((1-ζ^3)*(t*s)) - (1-2*ζ^9)*t - t*s + Real.exp (-(ζ^3))*t*s) ≤
      ζ^3 * Real.exp (-t) := by
  have ht := h.tp
  have hz := h.pos
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hh := mul_le_mul_of_nonneg_right (quadratic (pow_pos hz 3).le) (mul_pos ht hs').le
  have ha : 3*ζ^3 ≤ s/2 := by
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le h.small 2) hz.le]
  have hb := mul_le_mul_of_nonneg_left ha (mul_pos ht (pow_pos hz 6)).le
  refine le_trans ?_ (h.decay (x:=t) (y:=t+t*ζ^9) le_rfl)
  exact Real.exp_le_exp.mpr (by linarith)

theorem from_link (h : Late r t ζ) (hr : ranked K W (i+1)) (hi : i+1 ≤ r)
    (hw : ∀ v, 0 < w v) (hg : Best K W w α G) (ha : 0 ≤ α) (ha' : α ≤ ζ^9)
    (hv : v ∈ sites G W) :
    survive (branch K (sites G W) v) (W \ sites G W) w t ≤ Real.exp (-((1-2*ζ^9)*t)) := by
  by_cases he : ∅ ∈ branch K (sites G W) v
  · rw [null he]; exact (Real.exp_pos _).le
  have ht := h.tp
  have hz := h.pos
  refine (plain h (link_rank hr he) (Nat.le_of_succ_le hi) hw (link_price hw hg ha hv)
    (by linarith [h.low_nine]) (by linarith : t/2 ≤ t)).trans ?_
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ ht.le
  have he' := pow_le_pow_of_le_one hz.le h.unit (show 9 ≤ 10 by decide)
  linarith [mul_nonneg ha (pow_pos hz 10).le,pow_pos hz 9]

end
end Flagship.Containers.Routing.Precision

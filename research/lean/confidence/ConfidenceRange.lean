import ConfidenceInduction

/-!
# A bound up to a given horizon with an arbitrary cap on the price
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

def scale (M t : ℝ) := 8*M + Real.log (1+t)
def excess (h : ℕ) (M t : ℝ) :=
  9*(h:ℝ) + 2*scale M t*(1+Real.log (1+t/(2*scale M t)))

theorem scale_lower (hm : 1 ≤ M) (ht : 0 ≤ t) : 8 ≤ scale M t := by
  unfold scale
  linarith [Real.log_nonneg (by linarith : 1 ≤ 1+t)]

theorem initial (hm : 1 ≤ M) (ht : 0 ≤ t) (h : ℕ) :
    2*scale M t ≤ excess h M t := by
  have hp : 0 < scale M t := by linarith [scale_lower hm ht]
  have hl := Real.log_nonneg (show 1 ≤ 1+t/(2*scale M t) by
    exact le_add_of_nonneg_right (by positivity))
  unfold excess
  nlinarith [Nat.cast_nonneg (α:=ℝ) h]

theorem log_cap (hx : 0 < x) (hxy : x ≤ y) (hu : 0 < u) (ht : u ≤ t) :
    x + x*(Real.log u - Real.log x) ≤ y*(1+Real.log (1+t/y)) := by
  have hy := hx.trans_le hxy
  have ht' := hu.trans_le ht
  have hl := Real.log_nonneg (show 1 ≤ 1+t/y by exact le_add_of_nonneg_right (by positivity))
  have hn : u/y ≤ 1+t/y := by linarith [div_le_div_of_nonneg_right ht hy.le]
  have h₁ := Real.log_le_log (div_pos hu hy) hn
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hu.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hx.le
  rw [mul_sub x (y/x),mul_div_cancel₀ y hx.ne'] at h₃
  nlinarith [mul_le_mul_of_nonneg_left h₁ hx.le]

theorem below (hw : ∀ v, 0 < w v) (hm : 1 ≤ M)
    (hu : 0 ≤ u) (ht : u ≤ t) (hk : 1 ≤ k) (hl : (k:ℝ) ≤ 4*scale M t) (h : ℕ) :
    Valid W w k M (excess h M t*M) u := by
  have hs := scale_lower hm (hu.trans ht)
  have hh := initial hm (hu.trans ht) h
  have hv : (k:ℝ)/2 ≤ 2*scale M t := by linarith
  have hm₀ : 0 ≤ M := by linarith
  rcases le_or_gt u (k/2) with he|he
  · apply trivial hw hu
    exact mul_le_mul_of_nonneg_right (by linarith) hm₀
  intro H hr T h₀ h₁ hc
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hl' := log_cap (by positivity) hv (by linarith : 0 < u) ht
  have hf := (Profile.safe hr.base hu (fun v _ => hw v)).1
  rw [←Real.log_le_iff_le_exp hf]
  have h₂ := integrated hr hw hc hk he.le
  unfold Dloss curve at h₂
  unfold excess at *
  nlinarith [mul_le_mul_of_nonneg_right hl' h₀,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*scale M t*(1+Real.log (1+t/(2*scale M t))) by
      have : 0 < scale M t := by linarith
      have := Real.log_nonneg (show 1 ≤ 1+t/(2*scale M t) by
        exact le_add_of_nonneg_right (div_nonneg (hu.trans ht) (by positivity)))
      positivity),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hm₀]

end
end Flagship.Containers.Routing.Precision

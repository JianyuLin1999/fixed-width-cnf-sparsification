import FittingHeight

/-!
# Enough blocks at any admissible scale
-/
namespace Robust.Scale
open Finset Filter Design Flagship.Grouping
open scoped Classical Topology
noncomputable section
variable {k n t w W : ℕ} {s x c C T α : ℝ}

def reserve (k : ℕ) : ℝ := 2*((k:ℝ)+2)

theorem reserve_pos (k : ℕ) : 0 < reserve k := by unfold reserve; positivity

theorem floor_estimate {a b : ℝ} (hp : 0 < b) (ha : 2*b ≤ a) :
    let m := ⌊a/b⌋₊
    b*m ≤ a ∧ a ≤ 2*b*m := by
  dsimp
  have h₂ : 2 ≤ a/b := (le_div_iff₀ hp).mpr ha
  have h₁ := Nat.lt_floor_add_one (a/b)
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (by linarith))
  have h : a/b ≤ 2*⌊a/b⌋₊ := by linarith only [h₁,h₂]
  linarith only [(div_le_iff₀ hp).mp h]

theorem count {b d : ℝ} (hp : 0 < b) (hh : 0 < d) (ht : 1 ≤ T) (hn : x ≤ n) (hc : 2*b*T ≤ c)
    (hu : c*d ≤ x) :
    ∃ t : ℕ, T ≤ t ∧ (n:ℝ)/x ≤ t ∧ (n:ℝ) ≤ 2*b*t*d ∧
      b*t*d ≤ n := by
  have h₂ : 2*b ≤ c := (le_mul_of_one_le_right (by positivity) ht).trans hc
  have h₃ : 2*(b*d) ≤ x := by linarith only [mul_le_mul_of_nonneg_right h₂ hh.le,hu]
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h₃
  let t := ⌊(n:ℝ)/(b*d)⌋₊
  obtain ⟨h₄,h₅⟩ := floor_estimate (mul_pos hp hh) (h₃.trans hn)
  change b*d*t ≤ n at h₄
  change (n:ℝ) ≤ 2*(b*d)*t at h₅
  refine ⟨t,?_,?_,by linarith only [h₅],by linarith only [h₄]⟩
  · apply le_of_mul_le_mul_right _ (show 0 < 2*b*d by positivity)
    linarith only [mul_le_mul_of_nonneg_right hc hh.le,hu,hn,h₅]
  rw [div_le_iff₀ hx]
  linarith only [h₅,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) t)]

theorem named (hk : 2*k ≤ n) (hh : reserve k*t*h k w ≤ n) :
    (k+2)*t*widthUnit k w+k ≤ n := by
  have hn : 2*((k:ℝ)+2)*t*widthUnit k w ≤ n := hh
  have he : 2*(k+2)*t*widthUnit k w ≤ n := by exact_mod_cast hn
  linarith only [he,hk]

theorem budget {b d z : ℝ} (hp : 0 < b) (hh : 0 < d) (h₁ : (s+1+Real.log n)*x ≤ 2*n*(1+Real.log x))
    (hx : 1 ≤ x) (hα : 0 < α)
    (h₂ : 1+Real.log x ≤ z*w)
    (hn : (n:ℝ) ≤ 2*b*t*d) (hu : c*d ≤ x)
    (ha : 4*b*z ≤ α*c) :
    s+1+Real.log n ≤ α*(t*w) := by
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hx)
  calc
    _ ≤ _ := h₁
    _ ≤ 2*(2*b*t*d)*(z*w) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) h₂
        (by linarith only [Real.log_nonneg hx]) (by positivity)
    _ ≤ α*(t*w)*x := by
      linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (t:ℝ)*w*d),
        mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ α*(t*w))]

end
end Robust.Scale

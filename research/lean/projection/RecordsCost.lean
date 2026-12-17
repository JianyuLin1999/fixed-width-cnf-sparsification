import ProbeExpenses

/-!
# The transcript entropy even for very many blocks
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {ρ t w x y : ℝ} {D : ℕ}

namespace Regime
variable (h : Regime ρ t w x y D)
include h

theorem short_le {R : Type} [Fintype R] (hR : size R = t*y) :
    (short (ρ*(D*y)) R:ℝ)*(ρ*D) ≤ t := by
  have hy := h.yp
  have hd := h.Dp
  have ht := h.tp
  have hp := h.pos
  have hs := Nat.floor_le (show 0 ≤ size R/(ρ*(D*y)) by rw [hR]; positivity)
  have he := (le_div_iff₀ (by positivity : 0 < ρ*(D*y))).mp hs
  rw [hR] at he
  rw [short,hR]
  apply le_of_mul_le_mul_right _ hy
  linarith only [he]

theorem exp_records {a : ℝ} (ha : 0 ≤ a) (hs : a*(ρ*D) ≤ t) :
    2*Real.exp (t + a*Real.log x)*spreadCost ρ t w ≤ cut ρ t w := by
  have ht : a*Real.log x ≤ ρ*t*w/128 := by
    linarith only [mul_le_mul_of_nonneg_left h.economy ha,
      mul_le_mul_of_nonneg_right hs (mul_pos h.pos h.slots).le]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    Real.exp_one_gt_two.le (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
  rw [spreadCost,cut,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [ht,h.many,mul_le_mul_of_nonneg_left h.sw h.tp.le]

theorem records {L R : Type} [Fintype L] [Fintype R] (hL : size L = t*x) (hR : size R = t*y) :
    2*(Typical.volume (Fintype.card L) (short (ρ*(D*y)) R):ℝ)*spreadCost ρ t w ≤
    cut ρ t w := by
  have hh := Flagship.Grouping.tilted h.x1
    (show (Fintype.card L:ℝ) ≤ t*x from hL.le) (short (ρ*(D*y)) R)
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
    (Real.exp_pos _).le) (h.exp_records (by positivity) (h.short_le hR))

theorem left_side {a : ℝ} (ha : 0 ≤ a) (hs : a*(ρ*D) ≤ t) :
    ρ*w/(8*y)*(ρ*(D*y))*a + 2*price ρ w x y*(D*(t*x*y)) ≤
    ρ*w/(8*y)*(ρ*(D*y))*(ρ/8*(t*w)) := by
  have hp := h.pos
  have hw := h.slots
  have hx := h.xp
  have hy := h.yp
  have ht := h.tp
  have h₁ : a ≤ ρ*t*w/16 := by
    linarith only [(le_mul_of_one_le_right ha h.ratio).trans hs,
      mul_le_mul_of_nonneg_left h.sw h.tp.le,h.many]
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) _) ?_
  unfold price
  field_simp
  ring_nf
  linarith [show 0 ≤ ρ^3*w^2*D*t by positivity]

theorem test {L R : Type} [Fintype L] [Fintype R] (hL : size L = t*x) (hR : size R = t*y)
    {X Y : ℕ} (he : (X:ℝ) = x) (he' : (Y:ℝ) = y) :
    Valid (optionTest ρ t w x y D X Y) L R := by
  have hp := h.pos
  have hw := h.slots
  have hx := h.xp
  have hy := h.yp
  have ht := h.tp
  have hd := h.Dp
  have hX : 0 < X := Nat.cast_pos (α:=ℝ) |>.mp (he.ge.trans_lt' hx)
  have hY : 0 < Y := Nat.cast_pos (α:=ℝ) |>.mp (he'.ge.trans_lt' hy)
  refine ⟨?_,?_,hp,by simp only [optionTest]; linarith only [h.small],?_,h.maxCost.1,(Real.exp_pos _).le,
    (Real.exp_pos _).le,Real.exp_pos _,?_,?_,?_,?_⟩
  · constructor
    · exact Nat.mul_pos hd hY
    · exact Nat.mul_pos hd hX
    · simp only [optionTest,hL,Nat.cast_mul,he']
      ring
    · simp only [optionTest,hR,Nat.cast_mul,he]
      exact le_of_eq (by ring)
    simp only [optionTest,hR,Nat.cast_mul,he]
    linarith only [show 0 ≤ D*(t*x*y) by positivity]
  · simp only [optionTest]; positivity
  · simp only [optionTest]; positivity
  · simp only [optionTest,hR]
    exact le_of_eq (by field_simp)
  · simp only [optionTest,Nat.cast_mul,he']
    exact h.left_side (by positivity) (h.short_le hR)
  · simp only [optionTest,Nat.cast_mul,he']
    exact h.records hL hR
  simpa only [optionTest,size_prod,hL,hR] using h.sampled

end Regime

end
end Robust

import ReuseScalar

/-!
# When a large child fails to fire
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

theorem Scale.redirect (h : Scale b t (i+j)) (hi : 0 < i) (hj : 0 < j)
    (hx : 0 ≤ x) (hs : x ≤ 1/(4*b)) (hz : 0 ≤ z)
    (hz' : z ≤ Real.exp (-(3*t/4))) :
    (1-z)*Real.exp (-(slope t i*x))+z*Real.exp (b*t/2*x) ≤
      Real.exp (-(slope t (i+j)*x)) := by
  have hr : 0 < i+j := by omega
  have hb := h.pos
  have ht := h.time
  have hh := (h.reduce hi (by omega)).lower
  have hu := slope_upper hi t
  have hd := slope_gap hi (by omega : i < i+j) t
  let u := slope t i
  let d := b*t/2+u
  have hd₀ : 0 ≤ d := by unfold d u; nlinarith
  have hd₁ : d ≤ b*t := by unfold d u; nlinarith
  have hd₂ : d*x ≤ t/4 := by
    refine (mul_le_mul_of_nonneg_right hd₁ hx).trans ?_
    refine (mul_le_mul_of_nonneg_left hs (by nlinarith : 0 ≤ b*t)).trans ?_
    have hb' : 0 < b := by linarith
    field_simp
    linarith
  have hc : z * d * Real.exp (d*x) ≤ u - slope t (i+j) := by
    calc
      _ ≤ Real.exp (-(3*t/4)) * (b*t) * Real.exp (t/4) :=
        mul_le_mul (mul_le_mul hz' hd₁ hd₀ (Real.exp_pos _).le)
          (Real.exp_le_exp.mpr hd₂) (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hd₀.trans hd₁))
      _ = b*t*Real.exp (-(t/2)) := by
        rw [mul_comm (Real.exp _),mul_assoc,←Real.exp_add]
        ring_nf
      _ ≤ 1/((i+j:ℕ):ℝ) := h.small hr
      _ ≤ u-slope t (i+j) := by
        change _ ≤ slope t i - _
        linarith [show 0 < 1/((i+j:ℕ):ℝ) by positivity]
  have hs₁ : Real.exp (d*x) - 1 ≤ d*x*Real.exp (d*x) := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(d*x)))
       (Real.exp_pos (d*x)).le
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
    linarith
  have he : z*(Real.exp (d*x)-1) ≤ (u - slope t (i+j))*x := by
    refine (mul_le_mul_of_nonneg_left hs₁ hz).trans ?_
    linarith [mul_le_mul_of_nonneg_right hc hx]
  calc
    _ = Real.exp (-(u*x))*(1+z*(Real.exp (d*x)-1)) := by
      have hx' : Real.exp (-(u*x))*Real.exp (d*x) = Real.exp (b*t/2*x) := by
        rw [←Real.exp_add]; unfold d; congr 1; ring
      rw [←hx']; dsimp only [u]; ring
    _ ≤ Real.exp (-(u*x))*Real.exp ((u - slope t (i+j))*x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((u-slope t (i+j))*x)])
        (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end
end Flagship.Containers.Routing.Reused

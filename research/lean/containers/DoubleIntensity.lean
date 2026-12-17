import HeadTransfer

/-!
# A two-intensity exponential moment inequality for distance functions
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


theorem scale_exp (hs : 0 ≤ x) (hs' : x ≤ 1) (h₀ : 0 ≤ d) (hd : d ≤ 1) :
    1 + x^2*(Real.exp d-1) ≤ Real.exp (x*d) := by
  rcases le_or_gt (x*(Real.exp d-1)) d with hl | hl
  · linarith [mul_le_mul_of_nonneg_left hl hs,Real.add_one_le_exp (x*d)]
  have hn : d * Real.exp d ≤ (1+x)*(Real.exp d-1) := by
    have he := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h₀)
    linarith [mul_le_mul_of_nonneg_right hd he]
  have h₁ := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hs')
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x*d-d)) (Real.exp_pos d).le
  rw [←Real.exp_add,sub_add_cancel] at h₂
  linarith

theorem coordinate (ha : 0 ≤ a) (hxy : x ≤ y) (hd : y ≤ x+1) :
    (1-chance (2*a))*Real.exp (-x) + chance (2*a)*Real.exp (-y) ≤
    Real.exp (-((1-chance a)*x + chance a*y)) := by
  let s := Real.exp (-a)
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hs' : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := scale_exp hs hs' (sub_nonneg.mpr hxy) (show y-x ≤ 1 by linarith)
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-y)).le
  rw [mul_add,mul_one,mul_left_comm _ (s^2),mul_sub,←Real.exp_add,
    show -y+(y-x) = -x by ring, mul_one,←Real.exp_add] at hh
  have hc : chance a = 1-s := rfl
  have he : chance (2*a) = 1 - s^2 := by
    rw [chance,show -(2*a) = -a + -a by ring,Real.exp_add,pow_two]
  rw [he,hc,show -((1-(1-s))*x+(1-s)*y) = -y+s*(y-x) by ring]
  linarith



end
end Flagship.Containers.Routing

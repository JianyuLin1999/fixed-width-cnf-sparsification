import SmallFee

/-!
# Paying for additive error without any lower limit on the budget
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}


def expense (j : ℕ) (K M : ℝ) := M+K*M*(M+1)/j

theorem expense_mono (j : ℕ) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : a ≤ b) :
    expense j K a ≤ expense j K b := by
  have := ha.trans hb
  unfold expense
  gcongr

theorem rare_absorb (hj : (4:ℝ) ≤ j) (hK : 0 ≤ K) (hb : 0 ≤ b)
    (hb' : b*j ≤ 1) (hm : 0 ≤ M) (hM : 4*j*M ≤ 1) :
    Real.exp (-expense j (K+4) M) ≤ 1-(1+b)*M := by
  have hj' : 0 < (j:ℝ) := by linarith
  have hb₁ : b ≤ 1/4 := by nlinarith
  have hv : M ≤ 1/16 := by nlinarith
  let x := M+4*M/j
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 2*M := by
    have : 4*M/j ≤ M := (div_le_iff₀ hj').mpr (by nlinarith)
    unfold x
    linarith
  have he : x ≤ expense j (K+4) M := by
    unfold expense x
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hj'.le
    exact (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ K+4) hm).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hu : (1+b)*M*(1+x) ≤ x := by
    have hl : (1+b)*x ≤ 4*M :=
      (mul_le_mul (by linarith : 1+b ≤ 2) hx' hx (by norm_num)).trans_eq (by ring)
    have hc : (b+(1+b)*x)*j ≤ 4 := by nlinarith
    have ha := mul_le_mul_of_nonneg_left ((le_div_iff₀ hj').mpr hc) hm
    unfold x at *
    calc
      _ = M + M*(b+(1+b)*(M+4*M/j)) := by ring
      _ ≤ M + M*(4/j) := add_le_add le_rfl ha
      _ = _ := by ring
  apply (Real.exp_le_exp.mpr (neg_le_neg he)).trans
  rw [Real.exp_neg,inv_eq_one_div]
  apply (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)).trans
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu]

theorem residual_absorb (hj : 0 < (j:ℝ)) (hj' : (j:ℝ) ≤ 2*R)
    (hm : 0 ≤ M) (hM : 1 ≤ 4*j*M)
    (hd : 4*R^2 ≤ Real.exp (c/2*R)) (hx : expense j (K+4) M ≤ c/2*R) :
    Real.exp (-expense j (K+4) M) ≤ Real.exp (-expense j K M)-price c R := by
  let D := expense j (K+4) M
  let E := expense j K M
  have hlo : 1 ≤ (D-E)*j^2 := by
    have he : (D-E)*j^2 = 4*j*M*(M+1) := by unfold D E expense;field_simp;ring
    rw [he]
    exact hM.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have ho : 0 ≤ D-E := by nlinarith [sq_nonneg (j:ℝ)]
  have hr : (j:ℝ)^2 ≤ Real.exp (c*R-D) := by
    apply le_trans _ (hd.trans (Real.exp_le_exp.mpr (show c/2*R ≤ c*R-D by
      unfold D; linarith)))
    nlinarith
  have hh := hlo.trans (mul_le_mul_of_nonneg_left hr ho)
  have hu : price c R ≤ (D-E)*Real.exp (-D) := by
    unfold price
    simpa only [mul_assoc,←Real.exp_add,show c*R-D + -(c*R) = -D by ring,one_mul] using
      (mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(c*R))).le)
  have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (D-E)) (Real.exp_pos (-D)).le
  rw [←Real.exp_add, show D-E + -D = -E by ring] at hv
  change Real.exp (-D) ≤ Real.exp (-E) - _
  linarith only [hu,hv]

end
end Typical.Survival

import DenseRange

/-!
# All linear-sized vertex sets at once

Both the vertex set and the requested fraction may depend on the host.
Only the minimum fraction c and the layer parameter γ are fixed.
-/
namespace Typical.Dense
open Finset Extensions Moments Induced Signal Packing Filter
open scoped Classical Topology
noncomputable section
variable {n s j : ℕ} {c γ x : ℝ}

def Thick (c γ : ℝ) (n : ℕ) (H : Graph n 2) :=
  ∀ U : Point n, c*n ≤ (U.card:ℝ) →
    expected U.card 2 (sizeAt 2 γ n) / 8 ≤ (inside H U (sizeAt 2 γ n)).card

theorem thick (hc : 0 < c) (hg : 1 < γ) (hg' : γ < 2) : WHP 2 (Thick c γ) := by
  apply WHP.of_exponential (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fits hc hg hg'] with n h
  let S := (univ : Finset (Point n)).filter (fun U => c*n ≤ (U.card:ℝ))
  let j := sizeAt 2 γ n
  have hh := all_tests S (fun U H => expected U.card 2 j / 8 ≤ (inside H U j).card)
    (u:=Real.exp (-2*n)) (fun U hU => fixed (h U.card (mem_filter.mp hU).2))
  have heq : Thick c γ n = (fun H => ∀ U ∈ S, expected U.card 2 j / 8 ≤ (inside H U j).card) := by
    funext H
    simp [Thick,S,j]
  rw [heq]
  apply hh.trans
  have hsize : (S.card:ℝ) ≤ (2:ℝ)^n := by
    have he := card_le_univ S
    simp only [Point,Fintype.card_finset,Fintype.card_fin] at he
    exact_mod_cast he
  apply (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le).trans
  rw [show (2:ℝ)^n = Real.exp (n*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg n)]

theorem scale_ideal (hx : 0 < x) (hx' : x ≤ 1) (hs : x*n ≤ (s:ℝ))
    (hj : (j:ℝ) ≤ γ*scale 2 n) :
    price (-γ * Real.log x) (scale 2 n) * ideal n 2 0 j ≤ ideal s 2 0 j := by
  have he : price (-γ * Real.log x) (scale 2 n) ≤ x^j := by
    rw [price,show x^j = Real.exp (j*Real.log x) by
      rw [Real.exp_nat_mul,Real.exp_log hx],Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonpos_right hj (Real.log_nonpos hx.le hx')]
  unfold ideal
  rw [volume_root (by decide : 0 < 2),volume_root (by decide : 0 < 2),
    ← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (fact_pos _).le
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_right he (show 0 ≤ (n:ℝ)^j by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hs _

theorem simultaneous (hc : 0 < c) (hg : 1 < γ) (hg' : γ < 2) :
    WHP 2 (fun n H => ∀ U : Point n, ∀ x : ℝ, c ≤ x → x ≤ 1 → x*n ≤ (U.card:ℝ) →
      price (-γ*Real.log x) (scale 2 n) * ideal n 2 0 (sizeAt 2 γ n) / 16 ≤
        (inside H U (sizeAt 2 γ n)).card) := by
  apply (thick hc hg hg').mono
  filter_upwards [fits hc hg hg',sizes (le_refl 2) hg hg'.le zero_lt_one,
    (scale_top (le_refl 2)).eventually_ge_atTop 1] with n h hj hr H hH U x hx hx' hu
  have hs := (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)).trans hu
  have hf := h U.card hs
  apply le_trans _ (hH U hs)
  have hj' : (sizeAt 2 γ n:ℝ) ≤ γ*scale 2 n := (Nat.cast_le.mpr hj.2.2.1).trans
    (Nat.floor_le (by positivity))
  linarith only [scale_ideal (hc.trans_le hx) hx' hu hj',
    expected_lower (by decide : 0 < 2) hf.spos hf.fits hf.collision]

end
end Typical.Dense

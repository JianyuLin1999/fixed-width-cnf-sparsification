import Secants
import LayerMoments

/-!
# Uniform sparse-overlap estimates throughout a window of layers
-/
namespace Typical.Moments
open Finset Filter Induced Extensions
open scoped Classical Topology
noncomputable section
variable {n k i t b : ℕ} {β γ c r : ℝ}

def repeatCost (c : ℝ) (n : ℕ) := Real.exp ((1-c)*Real.log n)
def varianceRate (r : ℝ) := (r^4)⁻¹

theorem variance_pos (hr : 0 < r) : 0 < varianceRate r := by
  unfold varianceRate
  positivity

theorem variance_low (hr : 1 ≤ r) : varianceRate r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ hr)

theorem secant_scale (hk : 2 ≤ k) (hn : 0 < n)
    (hc : divided k β γ = (1-c)*k)
    (hi : (i:ℝ) ≤ β*scale k n) (ht : ((i+t:ℕ):ℝ) ≤ γ*scale k n) :
    Secant k i t (repeatCost c n) := by
  intro u hu
  have hj : ((i+u:ℕ):ℝ) ≤ γ*scale k n :=
    (Nat.cast_le.mpr (by omega : i+u ≤ i+t)).trans ht
  have hh := secant_raw (by omega : 0 < k) u hi hj
  have hf : (k.factorial:ℝ) = k*((k-1).factorial:ℝ) := by
    exact_mod_cast (show k.factorial = k*(k-1).factorial by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.factorial_succ (k-1))
  rw [scale_power hk hn,logCoeff,hc,hf] at hh
  let d := (i+u).choose k - i.choose k
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hg := fact_pos (k-1)
  rw [repeatCost,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul,
    ← Real.exp_nat_mul,Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) * (k-1).factorial by positivity)
  apply le_trans (show (k:ℝ)*(k-1).factorial*((d:ℝ)*Real.log 2) ≤
      ((1-c)*k*(((k-1).factorial:ℝ) / Real.log 2 * Real.log n)*u)*Real.log 2 by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hh hl.le)
  exact le_of_eq (by field_simp)

theorem repeat_ratio (hn : 0 < n) (c : ℝ) :
    repeatCost c n / n = 1 / Real.exp (c*Real.log n) := by
  rw [repeatCost,sub_mul,one_mul,Real.exp_sub,Real.exp_log (by positivity)]
  field_simp

theorem sparse_num (hn : 0 < n) (hr : 1 ≤ r) (ht : (t:ℝ) ≤ 2*r)
    (h : 8*(b:ℝ)*r^7 ≤ Real.exp (c*Real.log n)) :
    (t:ℝ)*(b*t*t*repeatCost c n / n) ≤ varianceRate r := by
  have hr' : 0 < r := by linarith
  rw [mul_div_assoc,repeat_ratio hn,varianceRate]
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg t) ht 3
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (b:ℝ)*r^4 by positivity)]

theorem sparse_window (hk : 2 ≤ k) (hγ : γ ≤ 2) (h : divided k β γ < k)
    (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ i t : ℕ,
      (i:ℝ) ≤ β*scale k n → ((i+t:ℕ):ℝ) ≤ γ*scale k n →
      Sparse n k i t b (repeatCost c n) (varianceRate (scale k n)) := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  let c := 1-divided k β γ / k
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hp).mpr h)
  have he : divided k β γ = (1-c)*k := by unfold c; field_simp; ring
  refine ⟨c,hc,?_⟩
  filter_upwards [log_margin hk hc (8*b) 7,eventually_gt_atTop (0:ℕ),
    (scale_top hk).eventually_ge_atTop 1] with n hm hn hr i t hi ht
  have ht' : (t:ℝ) ≤ 2*scale k n := by
    rw [Nat.cast_add] at ht
    linarith [Nat.cast_nonneg i (α:=ℝ),mul_le_mul_of_nonneg_right hγ (show 0 ≤ scale k n by linarith)]
  have hw : 0 ≤ repeatCost c n := (Real.exp_pos _).le
  have hh := sparse_num hn hr ht' hm
  refine ⟨hn,hw,(variance_pos (by linarith)).le,secant_scale hk hn he hi ht,?_,hh⟩
  by_cases h₀ : t = 0
  · simp [h₀]
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero h₀
  exact (le_mul_of_one_le_left (by positivity) ht₁).trans (hh.trans (variance_low hr))

theorem collision_window (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, ∀ t : ℕ, (t:ℝ) ≤ 2*scale k n →
      t ≤ n ∧ (t:ℝ)^2 ≤ varianceRate (scale k n)*n := by
  filter_upwards [poly_small hk 4 6,(scale_top hk).eventually_ge_atTop 1] with n h hr t ht
  have hp : 0 < scale k n := by linarith
  have hh : (t:ℝ)^2 ≤ varianceRate (scale k n)*n := by
    apply (pow_le_pow_left₀ (by positivity) ht 2).trans
    rw [varianceRate,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_,hh⟩
  have hx := hh.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (variance_low hr))
  exact (show t ≤ t^2 from Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (by exact_mod_cast hx)

end
end Typical.Moments

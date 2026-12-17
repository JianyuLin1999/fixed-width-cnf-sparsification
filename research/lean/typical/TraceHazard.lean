import PriceLayers

/-!
# Closing the induction at the cumulative first-order cost
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem Tracked.hazard (hh : Tracked A F h j i x d)
    (ha : Uniform A j) (hi : i < j) (hn : 0 < n) (hf : Ranked h F)
    (ht : TraceTest A F h j d) (hx : 1 ≤ x) (hd : 0 ≤ d) :
    (1-x^h*changeAt F i)*tracked A F h j i d ≤ tracked A F h j (i+1) d := by
  let y := tracked A F h j i d
  have he (s : ℕ) (hs : s ∈ range h) : observing A F (part F s) h i ≤
      x^h * changeAt (part F s) i * y + addition h j h d := by
    have h := mem_range.mp hs
    exact (observe_upper hn hi hd h (part_uniform F s) ht hh).trans
      (add_le_add (tick_lower hn (part_uniform F s) h.le hx (tracked_nn A F _ _ _ hd) _)
        (addition_le (by omega) hd h.le))
  have hb := (layers_step ha hi hf).trans (sum_le_sum he)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,←mul_sum] at hb
  have h₁ : ∑ s ∈ range h, changeAt (part F s) i = changeAt F i := by
    simp only [changeAt,sum_sub_distrib,←tick_parts hf]
  rw [h₁] at hb
  change _ ≤ x^h*changeAt F i*y + leakage h j d at hb
  unfold y tracked at *
  rw [Nat.cast_succ]
  linarith only [hb]

def relative (h j : ℕ) (M : ℝ) := 2^h*h*M/j
def slacken (h j : ℕ) (M : ℝ) := 1 + 2*relative h j M

theorem rate_control (hn : 0 < n) (hi : i < j) (hf : Ranked h F)
    (hx : 1 ≤ x) (hx' : x ≤ 2) :
    x^h * changeAt F i ≤ relative h j (tick F j) := by
  rw [relative,le_div_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi) : 0 < (j:ℝ)),mul_assoc ((2:ℝ)^h),
    mul_assoc,mul_comm (changeAt _ _)]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hx) hx' _) (tick_upper hn hi hf)
    (mul_nonneg (Nat.cast_nonneg _) (tick_growth F i)) (by positivity)

theorem loss_rules (ha : 0 ≤ a) (hb : a ≤ 1/2) (hc : 0 ≤ c) (hd : c ≤ a)
    (hx : x = 1+2*a) :
    1 ≤ x*(1-c) ∧ Real.exp (-(x*c)) ≤ 1-c := by
  have h : 1 ≤ x*(1-c) := by
    rw [hx]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_left hd ha]
  refine ⟨h,?_⟩
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x*c))
    (show 0 ≤ 1-c by linarith)
  linarith only [h₁,mul_le_mul_of_nonneg_right h hc]

end
end Typical.Survival

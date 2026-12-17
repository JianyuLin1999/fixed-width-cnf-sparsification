import Shape

/-!
# Elementary finite bounds and asymptotic layer estimates
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k n j : ℕ} {x y z γ ε : ℝ}

def lowerPoint (k n j : ℕ) : ℝ := (↑(j+1-k:ℕ):ℝ) / scale k n

theorem expected_shape (hk : 2 ≤ k) (hn : 0 < n) (hr : 0 < scale k n) (j : ℕ) :
    expected n k j ≤ Real.exp (shape k (lowerPoint k n j) * speed k n + k*Real.log n) := by
  let x := lowerPoint k n j
  have hx : 0 ≤ x := by unfold x lowerPoint; positivity
  have he : x * scale k n = ↑(j+1-k:ℕ) := div_mul_cancel₀ _ hr.ne'
  have hl := edge_exp_lower hk hn hx hr.le he.le
  have hj : (j:ℝ) ≤ x*scale k n+k := by
    rw [he]
    exact_mod_cast (by omega : j ≤ j+1-k+k)
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  unfold expected
  rw [div_le_iff₀ (by positivity)]
  apply (Nat.cast_le.mpr (Nat.choose_le_pow n j)).trans
  rw [Nat.cast_pow,← Real.exp_log hp,Real.log_exp,← Real.exp_nat_mul,
    show (2:ℝ)^_ = Real.exp ((j.choose k:ℝ)*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],← Real.exp_add, Real.exp_le_exp]
  change _ ≤ (x-x^k/k)*speed k n + _ + _
  unfold speed at *
  linarith only [hl,mul_le_mul_of_nonneg_right hj hlog]

theorem eventual_point (hk : 2 ≤ k) (h : x < y) :
    ∀ᶠ n in atTop, ∀ j, cutoff k y n < j → x ≤ lowerPoint k n j := by
  filter_upwards [((scale_top hk).const_mul_atTop (sub_pos.mpr h)).eventually_ge_atTop (k:ℝ),
    (scale_top hk).eventually_gt_atTop 0] with n hi hr j hj
  have hh : y*scale k n < (j:ℝ) := Nat.floor_lt' (by omega : j ≠ 0) |>.mp hj
  have hu : (j:ℝ) ≤ ↑(j+1-k:ℕ)+ (k:ℝ) := by exact_mod_cast (by omega : j ≤ j+1-k+k)
  rw [lowerPoint,le_div_iff₀ hr]
  linarith

theorem anchor_shape (hk : 2 ≤ k) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ n in atTop, sizeExp k (shape k γ-ε) n ≤ ideal n k 0 (sizeAt k γ n) := by
  have hv : 0 < ε/(2*γ) := by positivity
  filter_upwards [anchor_lower hk (by omega : 0 < k) (show γ-ε/2 < γ by linarith),
    log_margin hk hv γ 1,(scale_top hk).eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℕ)] with n ha hsmall hr hn
  let j := sizeAt k γ n
  have hn₀ : 0 < n := by omega
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < (n:ℝ) := by positivity
  have hj : (j:ℝ) ≤ γ*scale k n := (Nat.cast_le.mpr (anchor_le _ _ _ _)).trans
    (Nat.floor_le (mul_pos hg hr).le)
  rw [pow_one] at hsmall
  have hf : (j.factorial:ℝ) ≤ Real.exp (ε/2*speed k n) := by
    apply (Nat.cast_le.mpr (Nat.factorial_le_pow j)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) (hj.trans hsmall) j).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    apply (mul_le_mul_of_nonneg_right hj
      (show 0 ≤ ε/(2*γ)*Real.log n by positivity)).trans_eq
    rw [speed]
    field_simp
  have hx := edge_exp hk hn₀ hj
  have hf' : 0 < (j.factorial:ℝ) := by positivity
  change sizeExp k (shape k γ-ε) n ≤ ideal n k 0 j
  rw [ideal,volume_root (by omega : 0 < k),le_div_iff₀ hf',le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (show 0 ≤ sizeExp k (shape k γ-ε) n from (Real.exp_pos _).le))
    (show 0 ≤ (2:ℝ)^(j.choose k) by positivity)).trans
  rw [sizeExp,shape,← Real.exp_add,
    show (2:ℝ)^(j.choose k) = Real.exp ((j.choose k:ℝ)*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ← Real.exp_add,show (n:ℝ)^j = Real.exp ((j:ℝ)*Real.log n) by
      rw [Real.exp_nat_mul,Real.exp_log hp],Real.exp_le_exp]
  change (γ-ε/2)*scale k n ≤ (j:ℝ) at ha
  unfold speed at hx ⊢
  linarith only [hx,mul_le_mul_of_nonneg_right ha hl.le]

end
end Typical.Profile

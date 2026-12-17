import TableAnchors

/-!
# Designs in a prescribed fraction of the vertex set
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter Blocks
open scoped Classical Topology
noncomputable section
variable {n m p t j : ℕ} {u v w a b γ α : ℝ} {M : ℕ → ℕ}

def copies (a : ℝ) (n : ℕ) := ⌈Real.exp (a*scale 2 n)⌉₊

theorem design_power (hu : 0 < u) (hv : 0 < v) (hw : v < w) (hw' : w < 1)
    (hg : 0 < γ) (ha : 0 < a+γ*Real.log v) :
    ∀ᶠ n in atTop, Designed (maskSize u n) (cutoff 2 γ n) (maskSize (u*w) n) (copies a n) := by
  have hk : 2 ≤ 2 := le_rfl
  have hthin := (scale_small hk).const_mul γ
  rw [mul_zero] at hthin
  filter_upwards [hthin.eventually_lt_const (show 0 < u*(w-v) from mul_pos hu (sub_pos.mpr hw)),
    exponential_margin hk ha (2*γ),(scale_top hk).eventually_gt_atTop 0,
    log_le_scale hk,eventually_gt_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop u,
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hu).eventually_ge_atTop 1]
    with n hs hE hr hl hn hu' hp
  let r := scale 2 n
  let j := cutoff 2 γ n
  let p := maskSize u n
  let t := maskSize (u*w) n
  have hn' : (0:ℝ) < n := by positivity
  have hpos : 0 < p := Nat.le_floor (by simpa using hp)
  have hp' : (p:ℝ) ≤ u*n := Nat.floor_le (by positivity)
  have hj : (j:ℝ) ≤ γ*r := Nat.floor_le (mul_pos hg hr).le
  have hh : γ*r < u*(w-v)*n := (div_lt_iff₀ hn').mp (by rw [mul_div_assoc]; exact hs)
  have hjt : j ≤ t := Nat.le_floor (hj.trans (by linarith [mul_pos (mul_pos hu hv) hn']))
  have htp : t ≤ p := Nat.floor_mono
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le hw'.le) hn'.le)
  have hp₀ : 0 < (p:ℝ) := by positivity
  have hvp : v ≤ (↑(t+1-j:ℕ):ℝ)/p := by
    rw [le_div_iff₀ hp₀,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    have ht : u*w*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [mul_le_mul_of_nonneg_left hp' hv.le,ht,hj,hh]
  have hw₀ : Real.exp (γ*r*Real.log v) ≤ ((↑(t+1-j:ℕ):ℝ)/p)^j := by
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hj
      (Real.log_nonpos hv.le (hw.trans hw').le))).trans
    rw [Real.exp_nat_mul,Real.exp_log hv]
    exact pow_le_pow_left₀ hv.le hvp _
  have hlog : Real.log p ≤ 2*r^2 := by
    have hp₂ : (p:ℝ) ≤ (n:ℝ)^2 := hp'.trans (by rw [sq];exact mul_le_mul_of_nonneg_right hu' hn'.le)
    have hh := Real.log_le_log hp₀ hp₂
    rw [Real.log_pow,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  refine ⟨hjt,htp,design_condition hpos hjt htp ?_⟩
  calc
    _ ≤ γ*r*(2*r^2) := mul_le_mul hj hlog (Real.log_nonneg (by exact_mod_cast hpos))
      (mul_pos hg hr).le
    _ = 2*γ*r^(2+1) := by ring
    _ < Real.exp ((a+γ*Real.log v)*r) := hE
    _ = Real.exp (a*r)*Real.exp (γ*r*Real.log v) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) hw₀ (Real.exp_pos _).le (Nat.cast_nonneg _)

end
end Typical.Tables

import MaskRate

/-!
# Slack and piece budgets for anchored tables
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter Blocks
open scoped Classical Topology
noncomputable section
variable {n m : ℕ} {u v w a b γ α ε : ℝ} {M : ℕ → ℕ}

theorem copies_le (hr : 0 ≤ scale 2 n) (ha : 0 < a) :
    (copies a n:ℝ) ≤ 2*Real.exp (a*scale 2 n) := by
  have hh : (copies a n:ℝ) < Real.exp (a*scale 2 n)+1 :=
    Nat.ceil_lt_add_one (Real.exp_pos _).le
  linarith [Real.one_le_exp (mul_nonneg ha.le hr)]

theorem anchor_budget (ha : 0 < a) (hα : a < α-m*Real.log 2)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    ∀ᶠ n : ℕ in atTop, n.choose m*copies a n ≤ M n := by
  obtain ⟨v,hv,hv'⟩ := exists_between (show (m:ℝ)*Real.log 2+a < α by linarith)
  filter_upwards [hM,rate.eventually_const_lt hv',(scale_top (le_refl 2)).eventually_gt_atTop 0,
    margin (le_refl 2) (sub_pos.mpr hv) 2 0,eventually_gt_atTop (0:ℕ)] with n hn hr hs he h
  rw [pow_zero,mul_one] at he
  have h₁ := Real.exp_le_exp.mpr ((lt_div_iff₀ hs).mp hr).le
  rw [Real.exp_log (Nat.cast_pos.mpr hn)] at h₁
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  apply le_trans _ h₁
  have hle : (n.choose m:ℝ) ≤ (n:ℝ)^m := by exact_mod_cast Nat.choose_le_pow n m
  apply (mul_le_mul hle (copies_le hs.le ha) (by positivity) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (Real.exp_pos (a*scale 2 n)).le)
    (show 0 ≤ (n:ℝ)^m by positivity)).trans_eq
  rw [show (n:ℝ)^m = Real.exp ((m:ℝ)*Real.log n) by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)],← Real.exp_add,← Real.exp_add,← Packing.graph_log h]
  congr 1
  ring

theorem coeff_eq (m : ℕ) (α b : ℝ) :
    coefficient m α b = Links.ratio m^2 * Real.exp (-2*((α-m*Real.log 2)/b)) := by
  have he : Links.ratio m = Real.exp (-((m:ℝ)*Real.log 2)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),Links.ratio,one_div]
  rw [coefficient,charge,he,sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem width_slack {d : ℝ} (h : (u*w)^2 < d) :
    ∃ y, u < y ∧ (y*w)^2 < d := by
  have hc : Continuous (fun y : ℝ => (y*w)^2) := by fun_prop
  have h₁ : ∀ᶠ y in 𝓝[>] u, u < y := self_mem_nhdsWithin
  exact (h₁.and ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const h)).exists

theorem table_slack (hα : m*Real.log 2 < α) (hb : 1 ≤ b) (he : 0 < ε) :
    ∃ a γ u v w : ℝ, 0 < a ∧ a < α-m*Real.log 2 ∧ b < γ ∧ Links.ratio m < u ∧
      0 < v ∧ v < w ∧ w < 1 ∧ 0 < a+γ*Real.log v ∧
      (u*w)^2 < coefficient m α b+ε/2 := by
  have hb₀ : 0 < b := by linarith
  obtain ⟨a,β,v,w,ha,hβ,hv,hw,hw',hc,hbit⟩ := slack 2 (div_pos (sub_pos.mpr hα) hb₀) he
  have hr : Links.ratio m ≤ 1 := div_le_self one_pos.le (one_le_pow₀ (by norm_num))
  have hp := Links.ratio_pos m
  norm_num only [Nat.cast_ofNat] at hbit
  have hl := mul_lt_mul_of_pos_left hbit (pow_pos hp 2)
  have hv' : (Links.ratio m*w)^2 < coefficient m α b+ε/2 := by
    rw [mul_pow,coeff_eq]
    have hm := pow_le_one₀ hp.le hr (n:=2)
    linarith [mul_le_mul_of_nonneg_right hm he.le]
  obtain ⟨u,hu,h⟩ := width_slack hv'
  have ha₀ : 0 < a := by
    have hh := mul_neg_of_pos_of_neg (show 0 < β by linarith) (Real.log_neg hv (hw.trans hw'))
    linarith
  exact ⟨a*b,β*b,u,v,w,mul_pos ha₀ hb₀,(lt_div_iff₀ hb₀).mp ha,lt_mul_of_one_lt_left hb₀ hβ,
    hu,hv,hw,hw',by linarith only [mul_pos hc hb₀],h⟩

end
end Typical.Tables

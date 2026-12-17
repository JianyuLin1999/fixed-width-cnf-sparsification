import WeightedPrefix

/-!
# Choosing the local error allowances
-/
namespace Typical.Extensions
open Finset Induced Filter Signal
open scoped Classical Topology
noncomputable section
variable {n k p : ℕ} {s b σ β r : ℝ}

def jump (r : ℝ) : ℝ := (r^2)⁻¹

theorem jump_pos (hr : 0 < r) : 0 < jump r := by unfold jump; positivity

theorem tol_zero (hk : 2 ≤ k) :
    Tendsto (fun n => tol (scale k n)) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp (scale_top hk)).inv_tendsto_atTop

theorem cumulative (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) (hs : 0 < s) :
    ∀ᶠ n in atTop, (cutoff k β n:ℝ)*jump (scale k n) ≤ s := by
  filter_upwards [cutoff_add hk hb hb' 0,(scale_top hk).eventually_gt_atTop 0,
    (scale_top hk).inv_tendsto_atTop.eventually_lt_const hs] with n h hr ht
  have he : (cutoff k β n:ℝ) ≤ scale k n := by simpa using h
  refine (mul_le_mul_of_nonneg_right he (jump_pos hr).le).trans ?_
  rw [jump,show scale k n * (scale k n ^ 2)⁻¹ = (scale k n)⁻¹ by field_simp]
  exact ht.le

theorem tolerance_budget (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1) (hs : 0 < σ) :
    ∀ᶠ n in atTop, 8 ≤ σ * jump (scale k n)^2 * loss n k (cutoff k β n) := by
  filter_upwards [cutoff_loss hk hb hb' 0 (8/σ) 4,(scale_top hk).eventually_gt_atTop 0]
    with n hm hr
  rw [Nat.add_zero] at hm
  rw [jump,inv_pow,← pow_mul,show 2*2 = (4:ℕ) by decide]
  field_simp at hm ⊢
  linarith

theorem tolerance_precision (hk : 2 ≤ k) (p : ℕ) :
    ∀ᶠ n in atTop, 16*(3^p*tol (scale k n)) ≤ jump (scale k n)^2 := by
  have ht := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp (scale_top hk)
  filter_upwards [ht.eventually_ge_atTop (16*3^p),(scale_top hk).eventually_gt_atTop 0] with n hm hr
  rw [jump,tol,inv_pow,← pow_mul]
  change 16*3^p ≤ scale k n^4 at hm
  norm_num
  field_simp
  linarith

theorem control_whp (hk : 2 ≤ k) (hp : k ≤ p) (hb : 0 < β) (hb' : β < 1) (hs : 0 < σ) :
    WHP k fun n H => Control H p (cutoff k β n) (tol (scale k n)) (jump (scale k n)) σ := by
  have ht := (tol_zero hk).const_mul ((3:ℝ)^p)
  rw [mul_zero] at ht
  apply WHP.mono (rows_whp hk hb hb')
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top hk).eventually_gt_atTop 0,
    ht.eventually_lt_const one_pos,tolerance_precision hk p,
    (tol_zero hk).eventually_lt_const hs,tolerance_budget hk hb hb' hs] with n hn hr h₀ h₁ h₂ h₃ H hR
  exact ⟨hn,hk,hp,hR,(tol_pos hr).le,h₀.le,jump_pos hr,h₁,h₂.le,h₃⟩

theorem choose_payment (hk : k ≤ p) (hs : 0 < s) :
    ∃ σ b : ℝ, 0 < σ ∧ 0 ≤ b ∧
      ∀ h, 3^p*h ≤ s/4 → Payment k p h σ s b := by
  have hp : (0:ℝ) < p.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h₁ : Continuous (fun x : ℝ => (1+2*x)^p) := by fun_prop
  have h₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), (1+2*x)^p < 1+s/4 :=
    (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (by simp; positivity)
  have h₃ : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨σ,hσ,hpay⟩ := (h₃.and h₂).exists
  obtain ⟨u,hu,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const (show 0 < s/8 by positivity))).exists
  refine ⟨σ,u*p.choose k,hσ,by positivity,fun _ hh => ⟨hs,by positivity,?_,hpay.le,hh⟩⟩
  rw [mul_div_cancel_right₀ _ hp.ne']
  exact hb.le

theorem payment_eventually (hk : 2 ≤ k) (hp : k ≤ p) (hs : 0 < s) :
    ∃ σ b : ℝ, 0 < σ ∧ 0 ≤ b ∧
      ∀ᶠ n in atTop, Payment k p (tol (scale k n)) σ s b := by
  obtain ⟨σ,b,hσ,hb,h⟩ := choose_payment hp hs
  have ht := (tol_zero hk).const_mul ((3:ℝ)^p)
  rw [mul_zero] at ht
  refine ⟨σ,b,hσ,hb,?_⟩
  filter_upwards [ht.eventually_lt_const (show 0 < s/4 by positivity)] with n hn
  exact h _ hn.le

end
end Typical.Extensions

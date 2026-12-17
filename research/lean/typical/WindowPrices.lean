import ForceVertex

/-!
# A price below the first graph transition

At support fraction x the exponents can be separated whenever
d < x² exp(-2 log(2)/γ). The same separation works for any fixed
load threshold z below x².
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {x y z d a b c γ : ℝ}

def rate (γ x : ℝ) := -γ*Real.log x
def mask (γ : ℝ) := Real.exp (-Real.log 2 / γ)
def cap (γ : ℝ) := mask γ ^ 2

theorem mask_pos (γ : ℝ) : 0 < mask γ := Real.exp_pos _
theorem cap_pos (γ : ℝ) : 0 < cap γ := pow_pos (mask_pos _) _

theorem coefficient_zero (γ a : ℝ) : coefficient 0 a γ = Real.exp (-(a/γ)*2) := by
  simp [coefficient,charge]

theorem shifted (hg : 0 < γ) (hx : 0 < x) (a : ℝ) :
    coefficient 0 (a+rate γ x) γ = coefficient 0 a γ * x^2 := by
  rw [coefficient_zero,coefficient_zero,rate,
    show x^2 = Real.exp (Real.log x * 2) by
      rw [mul_two,Real.exp_add,Real.exp_log hx,pow_two],← Real.exp_add]
  congr 1
  field_simp
  ring

theorem cap_coefficient (γ : ℝ) : cap γ = coefficient 0 (Real.log 2) γ := by
  rw [cap,mask,coefficient_zero,neg_div,mul_two,Real.exp_add,sq]

theorem quarter (hg : 0 < γ) : coefficient 0 (γ*Real.log 2) γ = 1/4 := by
  rw [coefficient_zero,mul_div_cancel_left₀ _ hg.ne',neg_mul,Real.exp_neg,mul_two,
    Real.exp_add,Real.exp_log (by norm_num)]
  norm_num

theorem rate_room (hg : 0 < γ) (hg' : γ ≤ 2) (hx : 0 < x)
    (hd : 1/4 ≤ d) (h : d < cap γ*x^2) : rate γ x < Real.log 2 := by
  rw [cap_coefficient,← shifted hg hx] at h
  have hh := hd.trans_lt h
  rw [← quarter hg,coefficient_zero,coefficient_zero,Real.exp_lt_exp] at hh
  have hu : (Real.log 2+rate γ x)/γ < (γ*Real.log 2)/γ := by linarith only [hh]
  rw [div_lt_div_iff_of_pos_right hg] at hu
  linarith [mul_le_mul_of_nonneg_right hg' log2_pos.le]

theorem room_left {f : ℝ → ℝ} (hf : ContinuousAt f x) (ha : 0 < x) (hh : f x < y) :
    ∃ c, 0 < c ∧ c < x ∧ f c < y := by
  have hlt : ∀ᶠ c in 𝓝[<] x, c < x := self_mem_nhdsWithin
  exact (((eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds).and
    (hlt.and ((hf.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hh))).exists

theorem select (hg : 1 < γ) (hg' : γ ≤ 2) (hx : 0 < x)
    (hd : 1/4 ≤ d) (h : d < cap γ*x^2) (hz : z < x^2) :
    ∃ c a b, 0 < c ∧ c < x ∧ Real.log 2 + rate γ c < a ∧ a-Real.log 2 < b ∧
      b < Real.log 2 ∧ d < coefficient 0 a γ ∧ z < coefficient 0 b γ := by
  have hg₀ : 0 < γ := by linarith
  have hs := rate_room hg₀ hg' hx hd h
  have ht : z < coefficient 0 (rate γ x) γ := by
    have he := shifted hg₀ hx 0
    simp only [zero_add] at he
    rw [he,coefficient_zero]
    simpa using hz
  rw [cap_coefficient,← shifted hg₀ hx] at h
  have hc : Continuous (fun u => coefficient 0 u γ) := by unfold coefficient charge; fun_prop
  have hr : ∀ᶠ b in 𝓝[>] (rate γ x), rate γ x < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb',hz'⟩ := (hr.and (((eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds).and
    ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ht))).exists
  have hu : ∀ᶠ a in 𝓝[>] (Real.log 2+rate γ x), Real.log 2+rate γ x < a := self_mem_nhdsWithin
  have hu' : Real.log 2+rate γ x < Real.log 2+b := by linarith
  obtain ⟨a,ha,ha',hd'⟩ := (hu.and (((eventually_lt_nhds hu').filter_mono nhdsWithin_le_nhds).and
    ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt h))).exists
  obtain ⟨c,hc₁,hc₂,hc₃⟩ := room_left (f:=fun y => Real.log 2 + rate γ y)
    (by unfold rate; fun_prop (disch:=exact hx.ne')) hx ha
  exact ⟨c,a,b,hc₁,hc₂,hc₃,by linarith,hb',hd',hz'⟩

end
end Typical.FirstWindow

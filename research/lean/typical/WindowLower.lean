import PairBudget

/-!
# Closed-form strong converse throughout the first graph window
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {b x y z d γ ρ ε : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem left_value (h : floorX b < residual b ρ) (he : 0 < ε) :
    ∃ x, floorX b < x ∧ x < residual b ρ ∧ value b ρ-ε/4 < cap b*x^2 := by
  let s := residual b ρ
  have hc : ContinuousAt (fun x => cap b*x^2) s := by fun_prop
  have hl : ∀ᶠ x in 𝓝[<] s, x < s := self_mem_nhdsWithin
  have ht : value b ρ-ε/4 < cap b*s^2 := sub_lt_self _ (by positivity)
  exact (((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).and
    (hl.and ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt ht))).exists

theorem quarter_lower (hb : 1 < b) (hb' : b ≤ 2) (hs : AtMost 2 b err)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2))) :
    Lower 2 M err (1/4) := by
  have ht := Links.lower (m:=1) log2_pos.le (by norm_num; linarith [log2_pos]) hb hb' hs hlog
  have he : coefficient 1 (Real.log 2) b = 1/4 := by
    rw [Tables.coeff_eq]
    norm_num [Links.ratio]
  rwa [he] at ht

theorem lower (hb : 1 < b) (hb' : b ≤ 2) (hs : AtMost 2 b err) (hρ : 0 ≤ ρ)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    Lower 2 M err (value b ρ) := by
  rcases (feasible_residual b ρ).1.eq_or_lt with h|h
  · rw [value,← h,floor_value]
    exact quarter_lower hb hb' hs hlog
  intro ε he D hD
  obtain ⟨x,hx,hx',hc⟩ := left_value h he
  have hp := (floor_pos b).trans hx
  have hh : 1/4 < cap b*x^2 := by
    rw [← floor_value b]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx (floor_pos b).le (by decide)) (cap_pos _)
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hh hc)
  obtain ⟨hd₁,hd₂⟩ := max_lt_iff.mp hd
  obtain ⟨γ,hg,hg',hw⟩ := usable hb hb' hp (hx'.le.trans (residual_le hb.le hρ)) hd₁.le hd'
  have hm : ∀ᶠ n : ℕ in atTop, (M n:ℝ) < need x (last b x)*n := by
    filter_upwards [hr.eventually_lt_const (residual_below hx.le hx'),
      eventually_gt_atTop (0:ℕ)] with n h₁ hn
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp h₁
  exact converse hg (hg'.trans_le hb') hg' he
    ((value_bounds hb.le hb' hρ).2.trans (by norm_num)) hd₂.le hw hs hm D hD

end
end Typical.FirstWindow

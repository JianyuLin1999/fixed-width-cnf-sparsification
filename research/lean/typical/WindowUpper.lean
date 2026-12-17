import RankRates

/-!
# A matching dictionary at the explicit first-window value
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Packing Filter Links Tables Ranks Profile
open scoped Classical Topology
noncomputable section
variable {b ε ρ : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem cap_eq (b : ℝ) : cap b = Profile.cost 2 (Real.log 2) b := by
  rw [cap_coefficient,coefficient_zero,Profile.cost,Nat.cast_ofNat]
  congr 1
  ring

theorem right_value (h : residual b ρ < 1) (he : 0 < ε) :
    ∃ x, residual b ρ < x ∧ x < 1 ∧ cap b*x^2 < value b ρ+ε/2 := by
  let s := residual b ρ
  have hc : ContinuousAt (fun x => cap b*x^2) s := by fun_prop
  have hl : ∀ᶠ x in 𝓝[>] s, s < x := self_mem_nhdsWithin
  have ht : cap b*s^2 < value b ρ+ε/2 := lt_add_of_pos_right _ (by positivity)
  exact (hl.and (((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).and
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ht))).exists

theorem half_floor (hb : 1 ≤ b) : 1/2 ≤ floorX b := by
  have hm : mask b ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr log2_pos.le) (zero_le_one.trans hb))
  rw [floorX,le_div_iff₀ (mul_pos (by norm_num) (mask_pos _))]
  linarith

theorem upper (hb : 1 ≤ b) (hρ : 0 ≤ ρ)
    (hM : ∀ᶠ n in atTop, 0 < M n) (he : ∀ᶠ n in atTop, 0 ≤ err n)
    (hl : b = 2 ∨ AtLeast 2 b err)
    (hlog : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 (Real.log 2)))
    (hr : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 ρ)) :
    Upper 2 M err (value b ρ) := by
  have htail : b = boundary 2 ∨ AtLeast 2 b err := by rwa [boundary_two]
  rcases (residual_le hb hρ).eq_or_lt with h|h
  · rw [value,h,one_pow,mul_one,cap_eq]
    exact upper_profile (le_refl 2) log2_pos.le hb hM he htail hlog
  apply Partial.collect
  intro ε hε
  obtain ⟨x,hx,hx',hc⟩ := right_value h hε
  have hx₀ := (residual_pos b ρ).trans hx
  have hx₁ := (feasible_residual b ρ).1.trans hx.le
  have hx₂ := (half_floor hb).trans hx₁
  have hd := quarter_le hx₁
  have hcost := (demand_strict b hx).trans_le (feasible_residual b ρ).2
  obtain ⟨e,he₀,he₁⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/4)
    (show 0 < (value b ρ+ε/2-cap b*x^2)/4 by linarith))
  obtain ⟨he₂,he₃⟩ := lt_min_iff.mp he₁
  let c := cap b*x^2+4*e
  obtain ⟨a,γ,y,ha,ha',hg,hy,hy',hdes⟩ := Ranks.masks hb hx₀ hx'.le he₀
  have hc₀ : 0 ≤ c := by unfold c; linarith
  have ht := tail_ok (le_refl 2) hb hg he htail
  have hy₀ := (last_ge b hx₀.le hx'.le)
  refine ⟨fun n => dict n 2 (permit c n),permit_bits hε (by unfold c; linarith) hc₀,?_⟩
  apply WHP.success ((good he₀ he₂.le).and (show WHP 2 _ from ht))
  filter_upwards [hdes,enough ha ha' hx₀ hx'.le hcost hr,eventually_ge_atTop 4]
    with n hD hn h₄ H hH
  have hbn : maskSize (last b x) n ≤ n := Nat.cast_le.mp
    ((Nat.floor_le (mul_nonneg (hx₀.le.trans hy₀) (Nat.cast_nonneg n))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (last_le _ _)))
  have hcov := restrict_design hD (initial_le n (maskSize x n))
  have hs := solve hbn H (permit_masks n hy.le hy') hcov
    (fun _ _ hp => charge_lineup he₀.le hH.1 h₄ hx₂ hx'.le hd hp)
  exact mem_filter.mpr ⟨mem_univ _,(hs.more hn).represents hH.2⟩

end
end Typical.FirstWindow

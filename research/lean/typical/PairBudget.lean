import WindowGeometry

/-!
# The gain from pairing anchors

If the multiplier equals one, there is no paired interval. Otherwise
the extreme pair on [x,last b x] meets the budget. Every other reversed
pair has smaller or equal area.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {b x y z d γ : ℝ}

theorem factor_sq (b : ℝ) : 4*cap b-3/4 ≤ factor b ^ 2 := by
  by_cases h : 0 ≤ 4*cap b-3/4
  · apply (Real.sq_sqrt h).symm.le.trans
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  exact (le_of_not_ge h).trans (sq_nonneg _)

theorem factor_active {b : ℝ} (h : 1 < factor b) :
    factor b ^ 2 = 4*cap b-3/4 := by
  have hs : 1 < Real.sqrt (4*cap b-3/4) := lt_of_not_ge fun ht => h.not_ge (max_le le_rfl ht)
  have hp := Real.sqrt_pos.mp (zero_lt_one.trans hs)
  rw [factor,max_eq_right hs.le,Real.sq_sqrt hp.le]

theorem pair_threshold (b x : ℝ) :
    last b x = 1 ∨ 16*(cap b*x^2) ≤ 4*(last b x)^2+3*x^2 := by
  by_cases h : 1 ≤ factor b*x
  · exact Or.inl (min_eq_left h)
  right
  rw [last,min_eq_right (le_of_not_ge h),mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (factor_sq b) (sq_nonneg x)]

theorem pair_budget (h : x < last b x) (hx : 0 < x) :
    (last b x)^2/4 + 3*x^2/16 ≤ cap b*x^2 := by
  have hl : last b x ≤ factor b*x := min_le_right _ _
  have hf : 1 < factor b := (mul_lt_mul_iff_left₀ hx).mp (by simpa using h.trans_le hl)
  have hs := pow_le_pow_left₀ (hx.trans h).le hl 2
  rw [mul_pow,factor_active hf] at hs
  linarith only [hs]

theorem extreme (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z)
    {t : ℝ} (h : z+y ≤ t+x) :
    z^2/4+3*y^2/16 ≤ t^2/4+3*x^2/16 := by
  have ht : z ≤ t := by linarith
  have h₁ := mul_le_mul (show y-x ≤ t-z by linarith)
    (show y+x ≤ t+z by linarith) (by linarith) (by linarith)
  have h₂ := pow_le_pow_left₀ (hx.trans (hy.trans hz)) ht 2
  linarith only [h₁,h₂]

theorem usable (hb : 1 < b) (hb' : b ≤ 2) (hx : 0 < x) (hx' : x ≤ 1)
    (hd : 1/4 ≤ d) (hd' : d < cap b*x^2) :
    ∃ γ, 1 < γ ∧ γ < b ∧ Feasible γ d x (last b x) := by
  have hb₀ : b ≠ 0 := by linarith
  have hc : ContinuousAt (fun γ => cap γ*x^2) b := by
    unfold cap mask
    fun_prop (disch:=assumption)
  have hlt : ∀ᶠ γ in 𝓝[<] b, γ < b := self_mem_nhdsWithin
  obtain ⟨γ,hg,hg',hs⟩ := (((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds).and
    (hlt.and ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hd'))).exists
  refine ⟨γ,hg,hg',hd,hx,last_ge b hx.le hx',last_le _ _,hs,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (cap_upper hb.le hb') (sq_nonneg x),
      sq_nonneg x,hd']
  exact (pair_threshold b x).imp_right (fun h => by linarith only [hd',h])

end
end Typical.FirstWindow

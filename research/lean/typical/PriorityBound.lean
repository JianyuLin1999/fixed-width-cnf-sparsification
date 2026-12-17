import PriorityParameters

/-!
# An upper bound for the full range of normalized budgets
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}
variable {pieces : ℕ → ℕ} {err : ℕ → ℝ}


def Available (m : ℕ) (pieces : ℕ → ℕ) (c : ℝ) :=
  ∀ t : ℝ, t < c → ∀ᶠ n in atTop, t ≤ norm m n (pieces n)

theorem cost_simplify (m : ℕ) (y : ℝ) (hz : 0 < z) :
    cost m y z = density (m+1)*y^(m+1)/(m+1).factorial/z^m := by
  rw [cost,unitCost,div_pow,pow_succ z]
  field_simp

theorem cost_decreasing (hm : 1 ≤ m) (hy : 0 < y) (hz : 0 < z)
    (hz' : z < b) : cost m y b < cost m y z := by
  rw [cost_simplify _ _ (hz.trans hz'),cost_simplify _ _ hz]
  have hp := density_pos (m+1)
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (pow_lt_pow_left₀ hz' hz.le (by omega))

theorem more_groups (hm : 1 ≤ m) (hy : 0 < y) (hz : 0 < z)
    (hx : tableFraction m y z < x) :
    ∃ b, 0 < b ∧ cost m y b < cost m y z ∧ tableFraction m y b < x := by
  have hc : ContinuousAt (tableFraction m y) z := by
    have hm' : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have hn : z ≠ 0 := hz.ne'
    unfold tableFraction FirstWindow.mask
    fun_prop (disch:=positivity)
  have h₀ : ∀ᶠ b in 𝓝[>] z, z < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb'⟩ := (h₀.and ((hc.tendsto.mono_left
    nhdsWithin_le_nhds).eventually_lt_const hx)).exists
  exact ⟨b,hz.trans hb,cost_decreasing hm hy hz hb,hb'⟩

theorem room (hm : 1 ≤ m) (hy : 0 < y) (hy' : y ≤ 1) (hz : 0 < z)
    (hx : tableFraction m y z < x) (hh : cost m y z < c)
    (hc : Available m pieces c) (hd : ∀ᶠ n in atTop, 0 ≤ err n) :
    Tendsto (fun n => prob (successes (edges n 2) (dict n 2 (widthBits x n))
      (pieces n) (err n))) atTop (𝓝 1) := by
  obtain ⟨u,w,a,hu,hv,hw,ha,ha',hdes⟩ := design_space hm hy hz hx
  let η := (c-cost m y z)/3
  have he : 0 < η := div_pos (sub_pos.mpr hh) (by norm_num)
  have hw' := anchor_whp (max_lt_iff.mp hx).1
  have hf := fitted hm hy hy' hu hv hw hdes
  apply WHP.success ((hf.and hw').and (local_whp m hy hz he))
  have ht := hc (cost m y z+2*η) (by unfold η;linarith only [hh])
  filter_upwards [cheaper m ha ha' he,ht,hd,group_le hz m le_rfl,
      (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n hsmall hn hd' hg hr h H hH
  apply mem_filter.mpr
  refine ⟨mem_univ _,covers_all hH.1.1 hg.1 hg.2 hH.1.2.2 ?_ hd'⟩
  have hu' : norm m n (n.choose m*copies a n) +
      norm m n (localChosen m (cutoff 2 z n) (maskSize y n) H).card ≤ norm m n (pieces n) :=
    by linarith only [hsmall,hn,hH.2]
  unfold norm at hu'
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity),← add_mul,
    mul_le_mul_iff_left₀ (by positivity),← Nat.cast_add,Nat.cast_le] at hu'
  exact hu'

theorem priority_upper (hm : 1 ≤ m) (hy : 0 < y) (hy' : y ≤ 1) (hz : 0 < z)
    (hc : Available m pieces (cost m y z)) (hd : ∀ᶠ n in atTop, 0 ≤ err n) :
    Upper 2 pieces err (tableFraction m y z ^ 2) := by
  apply Partial.collect
  intro ε he
  obtain ⟨x,hx,hx'⟩ := pick_width m y z he
  obtain ⟨b,hb,hb',hw⟩ := more_groups hm hy hz hx
  have hp := (Links.ratio_pos _).trans (max_lt_iff.mp hx).1
  exact ⟨fun n => dict n 2 (widthBits x n),width_bound he hp hx',
    room hm hy hy' hb hw hb' hc hd⟩

end
end Typical.Buckets

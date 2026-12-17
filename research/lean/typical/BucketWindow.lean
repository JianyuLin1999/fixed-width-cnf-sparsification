import BucketSize

/-!
# Reaching the integer coefficient with subpolynomially fewer pieces

For m ≥ 1, use m+1 vertices per anchor and r=log₂ n. At normalised
budgets M r^m / n^(m+1) strictly above m^m/(m+1)!, the exact cost has
already reached the integer coefficient. The very same coefficient
works for all error sequences bounded away from one.
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n m : ℕ} {a ε δ : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem copies_small (ha : 0 < a) (ha' : a < (↑(m+1:ℕ):ℝ)*Real.log 2)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, norm m n (copies a n) ≤ ε := by
  filter_upwards [margin (le_refl 2) (sub_pos.mpr ha') (2/ε) m,
    (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n h hr hn
  have hs := mul_le_mul_of_nonneg_right h (Real.exp_pos (a*scale 2 n)).le
  rw [← Real.exp_add,show (↑(m+1:ℕ)*Real.log 2-a)*scale 2 n+a*scale 2 n =
    ↑(m+1:ℕ)*(Real.log 2*scale 2 n) by ring,Packing.graph_log hn,
    Real.exp_nat_mul,Real.exp_log (by positivity)] at hs
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he] at hs
  rw [norm,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (copies_le hr.le ha) (pow_pos hr _).le).trans
  linarith only [hs]

def Above (m : ℕ) (M : ℕ → ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, constant m + ε ≤ norm m n (M n)

theorem pay (hm : 1 ≤ m) (ha : 0 < a)
    (ha' : a < (↑(m+1:ℕ):ℝ)*Real.log 2) (hM : Above m M) :
    ∀ᶠ n in atTop, copies a n + count n (m+1) (groups m n) ≤ M n := by
  obtain ⟨ε,he,h⟩ := hM
  have hz : 0 < ε/2 := by positivity
  filter_upwards [h,copies_small ha ha' hz,count_eventually hm hz,
    (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n hn hp hc hr ht
  have hv : norm m n (copies a n) + norm m n (count n (m+1) (groups m n)) ≤ norm m n (M n) :=
    by linarith
  unfold norm at hv
  rw [← add_div,div_le_div_iff_of_pos_right (by positivity),← add_mul,
    mul_le_mul_iff_left₀ (by positivity),← Nat.cast_add,Nat.cast_le] at hv
  exact hv

theorem upper (hm : 1 ≤ m) (hM : Above m M) (hd : ∀ᶠ n in atTop, 0 ≤ err n) :
    Upper 2 M err (Links.ratio (m+1)^2) := by
  apply Partial.collect
  intro ε he
  obtain ⟨u,γ,a,hu,hb,hg,ha,ha',h⟩ := short_parameters m he
  refine ⟨fun n => dict n 2 (widthBits u n),
    width_bound he ((Links.ratio_pos _).trans hu) hb,?_⟩
  apply WHP.success (anchor_whp hu)
  filter_upwards [h,hd,enough_groups hm hg,pay hm ha ha' hM] with n hp he' hq hn H hH
  have hr := combined hq.1 hq.2 hp hH.2 hn
  obtain ⟨A,hA,hc,herr⟩ := hr
  exact mem_filter.mpr ⟨mem_univ _,A,hA,hc,herr.trans (mul_le_mul_of_nonneg_right he'
    (Nat.cast_nonneg _))⟩

theorem power_rate (m : ℕ) :
    Tendsto (fun n : ℕ => Real.log (↑(n^m:ℕ):ℝ)/scale 2 n) atTop (𝓝 (m*Real.log 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top (le_refl 2)).eventually_gt_atTop 0]
    with n hn hr
  rw [Nat.cast_pow,Real.log_pow,← Packing.graph_log hn]
  field_simp

theorem power_lower (m : ℕ) (hM : ∀ᶠ n : ℕ in atTop, M n ≤ n^m)
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Lower 2 M err (Links.ratio m^2) := by
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) Links.log2_pos.le
  have hc : Real.exp (-(2:ℕ)*((m:ℝ)*Real.log 2)) = Links.ratio m^2 := by
    rw [Nat.cast_ofNat,show -(2:ℝ)*((m:ℝ)*Real.log 2) =
      -((m:ℝ)*Real.log 2)+ -((m:ℝ)*Real.log 2) by ring,Real.exp_add,Real.exp_neg,Real.exp_nat_mul,
      Real.exp_log (by norm_num),Links.ratio,one_div,sq]
  have hd₀ : 0 ≤ δ := by obtain ⟨_,h,h'⟩ := he.exists; exact h.trans h'
  intro ε hε D hD
  rw [← hc] at hD
  have ht := lower_variable (le_refl 2) hp hd₀ hd hε (power_rate m) D err (he.mono fun _ h => h.2) hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => prob_nonneg _)
  filter_upwards [hM] with n hn
  apply prob_mono
  intro H hH
  obtain ⟨A,hA,hc,h⟩ := (mem_filter.mp hH).2
  exact mem_filter.mpr ⟨mem_univ _,A,hA,hc.trans hn,h⟩

theorem integer_plateau (hm : 1 ≤ m) (hM : Above m M)
    (hM' : ∀ᶠ n : ℕ in atTop, M n ≤ n^(m+1))
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 M err (Links.ratio (m+1)^2) :=
  ⟨power_lower _ hM' hd he,upper hm hM (he.mono fun _ h => h.1)⟩

end
end Typical.Buckets

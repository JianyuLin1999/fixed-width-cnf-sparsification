import Thinning

/-!
# Earlier attainment of the integer graph coefficient

The criterion below is sufficient. Its constant is not claimed to be
best possible.
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n m : ℕ} {c δ ε : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

def Sufficient (m : ℕ) (M : ℕ → ℕ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, thinned m + ε ≤ norm m n (M n)

theorem thinned_upper (hm : 1 ≤ m) (hM : Sufficient m M) (hd : ∀ᶠ n in atTop, 0 ≤ err n) :
    Upper 2 M err (Links.ratio (m+1)^2) := by
  obtain ⟨ε,he,h⟩ := hM
  have hz : 0 < ε/2 := by positivity
  apply Partial.collect
  intro η hη
  obtain ⟨u,γ,a,hu,hb,hg,ha,ha',hdes⟩ := short_parameters m hη
  refine ⟨fun n => dict n 2 (widthBits u n),
    width_bound hη ((Links.ratio_pos _).trans hu) hb,?_⟩
  apply WHP.success ((anchor_whp hu).and (chosen_whp hm hz))
  filter_upwards [hdes,hd,enough_groups hm hg,copies_small ha ha' hz,h,
    (scale_top (le_refl 2)).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with n hp he' hq hv hn hr ht H hH
  have hpaid : copies a n + (chosen (groups m n) m H).card ≤ M n := by
    have hw : norm m n (copies a n) + norm m n (chosen (groups m n) m H).card ≤ norm m n (M n) :=
      by linarith only [hH.2,hv,hn]
    unfold norm at hw
    rw [← add_div,div_le_div_iff_of_pos_right (by positivity),← add_mul,
      mul_le_mul_iff_left₀ (by positivity),← Nat.cast_add,Nat.cast_le] at hw
    exact hw
  have h₁ := short_cover hp le_rfl H (show groups m n*m+1 ≤ cutoff 2 γ n from hq.2)
  have h₂ := long_active hq.1 hH.1.2 (j:=n) le_rfl
  have hem : tail n H = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hx
    have hs : X.card ≤ n := by simpa using card_le_univ X
    exact hs.not_gt (mem_filter.mp hx).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,((h₁.union h₂).more hpaid).represents ?_⟩
  rw [hem,card_empty,Nat.cast_zero]
  positivity

theorem plateau (hm : 1 ≤ m) (hM : Sufficient m M)
    (hM' : ∀ᶠ n : ℕ in atTop, M n ≤ n^(m+1))
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 M err (Links.ratio (m+1)^2) :=
  ⟨power_lower _ hM' hd he,thinned_upper hm hM (he.mono fun _ h => h.1)⟩

theorem explicit_plateau (hm : 1 ≤ m) (hc : thinned m < c)
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 (pieceCount m c) err (Links.ratio (m+1)^2) ∧
    Tendsto (fun n : ℕ => (pieceCount m c n:ℝ)/(n:ℝ)^(m+1)) atTop (𝓝 0) := by
  have hp : 0 < c := lt_of_le_of_lt (by unfold thinned density constant; positivity) hc
  have ht := vanishing_fraction hm hp
  have h : Sufficient m (pieceCount m c) := by
    refine ⟨c-thinned m,sub_pos.mpr hc,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top (le_refl 2)).eventually_gt_atTop 0]
      with n hn hr
    rw [show thinned m + (c-thinned m) = c by ring,norm,
      le_div_iff₀ (by positivity),← div_le_iff₀ (by positivity)]
    exact Nat.le_ceil _
  refine ⟨plateau hm h ?_ hd he,ht⟩
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_gt_atTop (0:ℕ)]
    with n hs hn
  have hh := (div_lt_one (by positivity : 0 < (n:ℝ)^(m+1))).mp hs
  exact_mod_cast hh.le

/-- Every constant above 1/4 in front of n²/log₂ n suffices. -/
theorem second_quarter (hc : 1/4 < c) :
    Sharp 2 (pieceCount 1 c) (fun _ => 0) (1/16) := by
  have h : thinned 1 < c := by
    norm_num [thinned,constant,density] at *; exact hc
  have ht := (explicit_plateau (le_refl 1) h (by norm_num : (0:ℝ)<1)
    (err:=fun _ => 0) (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)).1
  norm_num [Links.ratio] at ht ⊢
  exact ht

end
end Typical.Buckets

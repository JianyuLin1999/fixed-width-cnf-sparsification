import PartialLower

/-!
# Upper bound for the full range of slowly varying error budgets
-/
namespace Typical.Signal
open Finset Filter Induced
open scoped Classical Topology
variable {k : ℕ}

theorem failure_complement {n : ℕ} (P : Graph n k → Prop) (S : Finset (Graph n k))
    (h : ∀ H, P H → H ∈ S) : 1 - prob (fails P) ≤ prob S := by
  have hu : (univ : Finset (Graph n k)) ⊆ S ∪ fails P := by
    intro H _
    by_cases he : P H
    · exact mem_union_left _ (h H he)
    · exact mem_union_right _ (mem_fails.mpr he)
  apply sub_le_iff_le_add.mpr
  rw [← prob_univ (E:=Edge n k)]
  unfold prob
  rw [← add_div]
  have hx := (card_le_card hu).trans (card_union_le S (fails P))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hx) (by positivity)

theorem WHP.success {P : ∀ n, Graph n k → Prop} (hp : WHP k P)
    {S : ∀ n, Finset (Graph n k)} (h : ∀ᶠ n in atTop, ∀ H, P n H → H ∈ S n) :
    Tendsto (fun n => prob (S n)) atTop (𝓝 1) := by
  unfold WHP at hp
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hp
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [h] with n hn
    exact failure_complement (P n) (S n) hn
  · filter_upwards with n
    exact prob_le_one (S n)

end Typical.Signal

namespace Typical.Partial
open Finset Filter Induced Signal Moments
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {M : ℕ → ℕ} {d : ℕ → ℝ} {α ε D : ℝ}

theorem Slow.cheap (hs : Slow k d) (hk : 2 ≤ k)
    (hd : ∀ᶠ n in atTop, 0 < d n) (hD : 0 < D) :
    ∀ᶠ n in atTop, costTail k D n ≤ d n/2 := by
  have hD' : 0 < D/2 := by positivity
  have ht := ((scale_top hk).const_mul_atTop hD').atTop_mul_atTop₀
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  unfold Slow at hs
  filter_upwards [hs.eventually_lt_const hD',ht.eventually_ge_atTop (Real.log 2),
    (scale_top hk).eventually_gt_atTop 0,eventually_gt_atTop (1:ℕ),hd] with n h hn hr hn' hp
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have he := (div_lt_iff₀ (mul_pos hr hl)).mp h
  change Real.log 2 ≤ D/2*scale k n*Real.log n at hn
  rw [costTail,le_div_iff₀ (by norm_num),← Real.exp_log (by norm_num : (0:ℝ)<2),
    ← Real.exp_add,← Real.exp_log hp,Real.exp_le_exp]
  linarith

theorem window_upper (hk : 2 ≤ k) (ha : 0 < α) (he : 0 < ε)
    (hM : ∀ᶠ n in atTop, 0 < M n) (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n < 1)
    (rate : Effective k M d α) (slow : Slow k d) :
    ∃ T : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((T n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+ε) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (T n) (M n) (d n))) atTop (𝓝 1) := by
  have hh : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n < 1 := hd.mono fun _ h => ⟨h.1.le,h.2⟩
  obtain ⟨a,β,u₀,u,ha',hβ,hp,hu,hu1,hc,hbit⟩ := slack k ha he
  have hj := eventual_design hk (boosted_pos hM hh) (boosted_rate hk hM hh rate)
    ha' hβ hp hu hu1 hc
  refine ⟨fun n => dictionary n k (maskSize u n), ?_, ?_⟩
  · filter_upwards [hj,metadata_small hk (show 0 < ε/2 by positivity),
      eventually_gt_atTop (0:ℕ)] with n hj' hn hn'
    have hu' : (maskSize u n : ℝ) ≤ u*n := Nat.floor_le
      (mul_nonneg (hp.trans hu).le (Nat.cast_nonneg _))
    apply (dictionary_bits hn' hj'.2.1 hu' k).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    linarith [mul_le_mul_of_nonneg_right hbit.le (Nat.cast_nonneg (n.choose k) (α:=ℝ))]
  · obtain ⟨c,hc,ht⟩ := high_whp hk hβ
    refine WHP.success ht ?_
    filter_upwards [hj,hh,slow.cheap hk (hd.mono fun _ h => h.1) hc] with n hj' hn ht' H hH
    exact mem_filter.mpr ⟨mem_univ _,partial_design (M:=M n) hj'.1 hj'.2.1 hj'.2.2
      hn.1 hn.2 (hH.trans (mul_le_mul_of_nonneg_right ht' (by positivity)))⟩

theorem zero_upper (k : ℕ) (he : 0 < ε) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 < d n ∧ d n < 1) :
    ∃ T : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((T n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*0)+ε) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (T n) (M n) (d n))) atTop (𝓝 1) := by
  refine ⟨fun n => dictionary n k n,?_,?_⟩
  · filter_upwards [hM] with n hn
    apply (Nat.cast_le.mpr (full_input n k hn).1 : ((dictionary n k n).card:ℝ) ≤ _).trans
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,mul_zero,Real.exp_zero]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · apply tendsto_const_nhds.congr'
    filter_upwards [hM,hd] with n hn he
    have h : successes (edges n k) (dictionary n k n) (M n) 0 = univ :=
      eq_univ_of_forall fun H => mem_filter.mpr ⟨mem_univ _,(full_input n k hn).2 H⟩
    apply le_antisymm _ (prob_le_one _)
    have hle := success_mono (D := dictionary n k n) (k := k) (M := M n) he.1.le
    rwa [h,prob_univ] at hle

end
end Typical.Partial

import Induced

/-!
# Limiting induced dictionaries

For positive rate, the only probabilistic premise is concentration of
the upper solution-size tail at each constant factor above the scale.
-/

namespace Typical.Induced
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {k : ℕ}

def logCoeff (k : ℕ) : ℝ := ((k-1).factorial : ℝ) / Real.log 2

def scale (k n : ℕ) : ℝ :=
  (logCoeff k * Real.log n)^(((k-1 : ℕ) : ℝ)⁻¹)

theorem logCoeff_pos (k : ℕ) : 0 < logCoeff k :=
  div_pos (by exact_mod_cast Nat.factorial_pos (k-1)) (Real.log_pos (by norm_num))

theorem scale_top (hk : 2 ≤ k) : Tendsto (scale k) atTop atTop := by
  have h : 0 < k-1 := by omega
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_rpow_atTop (by positivity : 0 < (((k-1 : ℕ) : ℝ)⁻¹))).comp
    (hl.const_mul_atTop (logCoeff_pos k))

theorem scale_power (hk : 2 ≤ k) {n : ℕ} (hn : 0 < n) :
    scale k n ^ (k-1) = logCoeff k * Real.log n := by
  have h : 0 < k-1 := by omega
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hp := logCoeff_pos k
  rw [scale, ← Real.rpow_mul_natCast (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem scale_small (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => scale k n / n) atTop (𝓝 0) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := hlog.const_mul (logCoeff k)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [(scale_top hk).eventually_gt_atTop 0] with n hn
    exact div_nonneg hn.le (Nat.cast_nonneg _)
  · filter_upwards [(scale_top hk).eventually_gt_atTop 1, eventually_gt_atTop (0 : ℕ)]
        with n hs hn
    change scale k n / n ≤ logCoeff k * (Real.log n / n)
    rw [← mul_div_assoc, ← scale_power hk hn]
    exact div_le_div_of_nonneg_right (le_self_pow₀ hs.le (by omega)) (by positivity)

theorem log_le_scale (hk : 2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ scale k n^k := by
  have h := (scale_top hk).const_mul_atTop (logCoeff_pos k)
  filter_upwards [h.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℕ)] with n hs hn
  have hlog := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  calc
    _ ≤ Real.log n * (logCoeff k * scale k n) := le_mul_of_one_le_right hlog hs
    _ = scale k n^(k-1) * scale k n := by rw [scale_power hk hn]; ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem exponential_margin (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, β * scale k n^(k+1) < Real.exp (c * scale k n) := by
  have ht := (Real.tendsto_exp_div_pow_atTop (k+1)).comp ((scale_top hk).const_mul_atTop hc)
  filter_upwards [ht.eventually_gt_atTop (β / c^(k+1)), (scale_top hk).eventually_gt_atTop 0]
    with n hn hs
  have hl : β / c^(k+1) < Real.exp (c * scale k n) / (c * scale k n)^(k+1) := hn
  rw [lt_div_iff₀ (by positivity), mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hl
  exact hl

/-- Choose a mask fraction u just above exp(-α), then give the coverage
probability room for both a larger cutoff and integer rounding. -/
theorem slack (k : ℕ) {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∃ a β u₀ u : ℝ, a < α ∧ 1 < β ∧ 0 < u₀ ∧ u₀ < u ∧ u < 1 ∧
      0 < a + β * Real.log u₀ ∧ u^k < Real.exp (-(k : ℝ)*α) + ε/2 := by
  let y := Real.exp (-α)
  have hy : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have heq : y^k = Real.exp (-(k : ℝ)*α) := by
    unfold y
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlim : Tendsto (fun x : ℝ => x^k) (𝓝[>] y) (𝓝 (y^k)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow k
  have hupper := hlim.eventually_lt_const
    (show y^k < Real.exp (-(k : ℝ)*α) + ε/2 by rw [heq]; linarith)
  have hright : ∀ᶠ x in 𝓝[>] y, y < x := self_mem_nhdsWithin
  have h1 : ∀ᶠ x in 𝓝[>] y, x < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hy
  obtain ⟨u,hyu,hu,hbit⟩ := (hright.and (h1.and hupper)).exists
  obtain ⟨u₀,hy₀,h₀⟩ := exists_between hyu
  have hp : 0 < u₀ := (Real.exp_pos _).trans hy₀
  have hlog : Real.log u₀ < 0 := Real.log_neg hp (h₀.trans hu)
  have hlo : -α < Real.log u₀ := by
    have hh := Real.log_lt_log (Real.exp_pos _) hy₀
    rwa [Real.log_exp] at hh
  obtain ⟨a,ha₀,ha₁⟩ := exists_between (show -Real.log u₀ < α by linarith)
  have hd := neg_pos.mpr hlog
  obtain ⟨β,hβ,hb⟩ := exists_between (show 1 < a / (-Real.log u₀) by
    rw [lt_div_iff₀ hd, one_mul]; exact ha₀)
  rw [lt_div_iff₀ hd] at hb
  exact ⟨a,β,u₀,u,ha₁,hβ,hp,h₀,hu,by linarith,hbit⟩

def cutoff (k : ℕ) (β : ℝ) (n : ℕ) : ℕ := ⌊β * scale k n⌋₊
def maskSize (u : ℝ) (n : ℕ) : ℕ := ⌊u * n⌋₊

def Designed (n j t M : ℕ) : Prop :=
  j ≤ t ∧ t ≤ n ∧ n.choose j * (n.choose t - (n-j).choose (t-j))^M < (n.choose t)^M

theorem eventual_design (hk : 2 ≤ k) {M : ℕ → ℕ} {α a β u₀ u : ℝ}
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n => Real.log (M n) / scale k n) atTop (𝓝 α))
    (ha : a < α) (hβ : 1 < β) (hp : 0 < u₀) (hu : u₀ < u) (hu1 : u < 1)
    (hc : 0 < a + β * Real.log u₀) :
    ∀ᶠ n : ℕ in atTop, Designed n (cutoff k β n) (maskSize u n) (M n) := by
  have hthin := (scale_small hk).const_mul β
  rw [mul_zero] at hthin
  filter_upwards [hM, rate.eventually_const_lt ha, (scale_top hk).eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ), log_le_scale hk, exponential_margin hk hc β,
    hthin.eventually_lt_const (sub_pos.mpr hu)] with n hm hrate hr hn hl hg hsmall
  let r := scale k n
  let j := cutoff k β n
  let t := maskSize u n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ' : 0 < β := by linarith
  have hp' := hp.trans hu
  have hsep : β * r < (u-u₀) * n :=
    (div_lt_iff₀ hn').mp (by rw [mul_div_assoc]; exact hsmall)
  have hj : (j : ℝ) ≤ β * r := Nat.floor_le (mul_pos hβ' hr).le
  have hjt : j ≤ t := Nat.floor_mono (by
    change β * r ≤ u * n
    linarith [mul_pos hp hn'])
  have htn : t ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn'.le hu1.le)
  have hb : u₀ ≤ ((t+1-j : ℕ) : ℝ) / n := by
    rw [le_div_iff₀ hn', Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hfloor : u * n < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨hjt, htn, design_condition hn hjt htn ?_⟩
  have hm' : Real.exp (a * r) ≤ (M n : ℝ) := by
    have hm0 : (0 : ℝ) < M n := Nat.cast_pos.mpr hm
    have hlog : a * r < Real.log (M n) := (lt_div_iff₀ hr).mp hrate
    exact ((Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log hm0)).le
  have hw : Real.exp (β * r * Real.log u₀) ≤ (((t+1-j : ℕ) : ℝ) / n)^j := by
    have hnlog := Real.log_nonpos hp.le (hu.trans hu1).le
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hj hnlog)).trans
    rw [Real.exp_nat_mul, Real.exp_log hp]
    exact pow_le_pow_left₀ hp.le hb j
  have hlog := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  calc
    _ ≤ (β * r) * r^k := mul_le_mul hj hl hlog (mul_pos hβ' hr).le
    _ = β * r^(k+1) := by ring
    _ < Real.exp ((a + β * Real.log u₀) * r) := hg
    _ = Real.exp (a * r) * Real.exp (β * r * Real.log u₀) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul hm' hw (Real.exp_pos _).le (by positivity)

/-- The leading constant in the dictionary upper bound for positive α.
The premise tail_bound is exactly the one-sided concentration input. -/
theorem typical_upper {M : ℕ → ℕ} {α δ ε : ℝ}
    (hk : 2 ≤ k) (ha : 0 < α) (he : 0 < ε)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n => Real.log (M n) / scale k n) atTop (𝓝 α))
    (tail_bound : ∀ β : ℝ, 1 < β →
      Tendsto (fun n => prob (largeTail n k (cutoff k β n) δ)) atTop (𝓝 0)) :
    ∃ D : ∀ n, Dictionary n,
      (∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
        (2 : ℝ)^((Real.exp (-(k : ℝ)*α)+ε) * n.choose k)) ∧
      Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 1) := by
  obtain ⟨a,β,u₀,u,ha',hβ,hp,hu,hu1,hc,hbit⟩ := slack k ha he
  have hj := eventual_design hk hM rate ha' hβ hp hu hu1 hc
  refine ⟨fun n => dictionary n k (maskSize u n), ?_, ?_⟩
  · filter_upwards [hj, metadata_small hk (show 0 < ε/2 by linarith),
      eventually_gt_atTop (0 : ℕ)] with n h hn hn0
    have hu' : (maskSize u n : ℝ) ≤ u * n :=
      Nat.floor_le (mul_nonneg (hp.trans hu).le (Nat.cast_nonneg _))
    apply (dictionary_bits hn0 h.2.1 hu' k).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith [mul_le_mul_of_nonneg_right hbit.le (Nat.cast_nonneg (n.choose k) : (0 : ℝ) ≤ _)]
  · have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (tail_bound β hβ)
    rw [sub_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    · filter_upwards [hj] with n h
      exact cover_probability h.1 h.2.1 h.2.2 k δ
    · filter_upwards with n
      rw [← prob_univ (E := Edge n k)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_univ _)))
        (by positivity)

end
end Typical.Induced

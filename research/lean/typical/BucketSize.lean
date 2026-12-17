import BucketCover

/-!
# Asymptotic cost of monochromatic anchors
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m : ℕ} {x a ε : ℝ}

def norm (m n M : ℕ) : ℝ := M*scale 2 n^m/(n:ℝ)^(m+1)
def constant (m : ℕ) : ℝ := (m:ℝ)^m/(m+1).factorial

theorem group_rounding (hm : 1 ≤ m) (hr : 0 ≤ scale 2 n) :
    (groups m n:ℝ)*m ≤ scale 2 n ∧
    scale 2 n < (groups m n:ℝ)*m+(m:ℝ)+1 := by
  have h : cutoff 2 1 n = ⌊scale 2 n⌋₊ := by simp [cutoff]
  have hu : (groups m n:ℝ)*m ≤ (cutoff 2 1 n:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (cutoff 2 1 n) m
  have hl : (cutoff 2 1 n:ℝ) ≤ (groups m n:ℝ)*m+(m:ℝ) := by
    have ht := Nat.lt_mul_div_succ (cutoff 2 1 n) hm
    rw [Nat.mul_succ,Nat.mul_comm m] at ht
    exact_mod_cast ht.le
  rw [h] at hu hl
  exact ⟨hu.trans (Nat.floor_le hr),by linarith [Nat.lt_floor_add_one (scale 2 n)]⟩

theorem group_top (hm : 1 ≤ m) :
    Tendsto (fun n => (groups m n:ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(scale_top (le_refl 2)).eventually_ge_atTop (b*m+m+1),
    (scale_top (le_refl 2)).eventually_ge_atTop 0] with n hn hr
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  linarith [(group_rounding hm hr).2]

theorem size_small (hm : 1 ≤ m) (hx : 0 < x) :
    ∀ᶠ n in atTop, (↑(n / groups m n + 1:ℕ):ℝ) * scale 2 n / n ≤ (m:ℝ)+x := by
  have hz : 0 < x/2 := by positivity
  filter_upwards [(group_top hm).eventually_gt_atTop 0,
    ((group_top hm).const_mul_atTop hz).eventually_ge_atTop ((m:ℝ)+1),
    (scale_top (le_refl 2)).eventually_ge_atTop 0,
    (scale_small (le_refl 2)).eventually_lt_const hz,
    eventually_gt_atTop (0:ℕ)] with n hq hq' hr hs hn
  let q := groups m n
  have hdiv : (↑(n/q):ℝ)*q ≤ n := by exact_mod_cast Nat.div_mul_le_self n q
  have hs' := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hs
  have hg := (group_rounding hm hr).2
  have hq₀ : 0 < (q:ℝ) := hq
  have h₀ : scale 2 n ≤ (q:ℝ)*(m+x/2) := by
    change (m:ℝ)+1 ≤ x/2*q at hq'
    unfold q at *
    linarith
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn),Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ hq₀
  change ((↑(n/q):ℝ)+1)*scale 2 n*q ≤ _
  linarith only [mul_le_mul_of_nonneg_right hdiv hr,
    mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hs'.le hq₀.le]

theorem count_bound (hm : 1 ≤ m) (hn : 0 < n) (hr : 0 < scale 2 n)
    (hs : (↑(n/groups m n+1:ℕ):ℝ)*scale 2 n/n ≤ (m:ℝ)+x) :
    norm m n (count n (m+1) (groups m n)) ≤
      (1/(m:ℝ))*((m:ℝ)+x)^(m+1)/(m+1).factorial := by
  let q := groups m n
  let t := n/q+1
  let r := scale 2 n
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht : 0 < (n:ℝ) := by positivity
  have hq : (q:ℝ)/r ≤ 1/m := by
    rw [div_le_div_iff₀ hr hp,one_mul]
    exact (group_rounding hm hr.le).1
  have hf := fact_pos (m+1)
  have h₁ : ((t.choose (m+1)):ℝ) ≤ (t:ℝ)^(m+1)/(m+1).factorial := Nat.choose_le_pow_div _ _
  have hd : 0 ≤ (t:ℝ)*r/n := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le) ht.le
  rw [norm,count,Nat.cast_mul]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg q))
      (pow_nonneg hr.le m)) (by positivity : 0 ≤ (n:ℝ)^(m+1))).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul hq (pow_le_pow_left₀ hd hs (m+1)) (pow_nonneg hd _) (by positivity)) hf.le)
  change (q:ℝ)*((t:ℝ)^(m+1)/_)*r^m/(n:ℝ)^(m+1) ≤ _
  have hr' : 0 < r := hr
  rw [div_pow,mul_pow,pow_succ r]
  field_simp
  exact le_rfl

theorem count_eventually (hm : 1 ≤ m) (he : 0 < ε) :
    ∀ᶠ n in atTop, norm m n (count n (m+1) (groups m n)) ≤ constant m + ε := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let f := fun x : ℝ => 1/(m:ℝ)*((m:ℝ)+x)^(m+1)/(m+1).factorial
  have hc : Continuous f := by unfold f; fun_prop
  have hf : f 0 = constant m := by
    unfold f constant
    rw [add_zero,pow_succ]
    field_simp
  have hq : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,h⟩ := (hq.and ((hc.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).eventually_lt_const (show f 0 < constant m+ε by rw [hf]; linarith))).exists
  filter_upwards [size_small hm hx,(scale_top (le_refl 2)).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hs hr hn
  exact (count_bound hm hn hr hs).trans h.le

end
end Typical.Buckets

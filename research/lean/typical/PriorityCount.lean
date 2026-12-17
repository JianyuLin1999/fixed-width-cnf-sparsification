import PriorityCover

/-!
# Counting the priority anchors with rounding in both parameters
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}


def unitCost (m : ℕ) (y z : ℝ) := z*(y/z)^(m+1)/(m+1).factorial
def cost (m : ℕ) (y z : ℝ) := density (m+1)*unitCost m y z

theorem class_size (hy : 0 < y) (hz : 0 < z) (he : 0 < ε) :
    ∀ᶠ n in atTop, (↑(maskSize y n / cutoff 2 z n + 1 : ℕ):ℝ)*scale 2 n/n ≤ y/z+ε := by
  have hq : Tendsto (fun n => (cutoff 2 z n:ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [((scale_top (le_refl 2)).const_mul_atTop hz).eventually_ge_atTop (b+1)]
      with n hn
    exact le_of_lt (by unfold cutoff;linarith [Nat.lt_floor_add_one (z*scale 2 n)])
  have hz' : 0 < ε/2 := by positivity
  filter_upwards [hq.eventually_gt_atTop 0,(hq.const_mul_atTop hz').eventually_ge_atTop (y/z),
    (scale_top (le_refl 2)).eventually_ge_atTop 0,
    (scale_small (le_refl 2)).eventually_lt_const hz',eventually_gt_atTop (0:ℕ)]
    with n hp hP hr hs hn
  let q := cutoff 2 z n
  let t := maskSize y n/q
  have h₀ : (t:ℝ)*q ≤ y*n := by
    have h : (t:ℝ)*q ≤ (maskSize y n:ℝ) := by exact_mod_cast Nat.div_mul_le_self (maskSize y n) q
    exact h.trans (Nat.floor_le (by positivity))
  have h₁ : y*scale 2 n ≤ (q:ℝ)*(y/z+ε/2) := by
    have hu : z*scale 2 n < (q:ℝ)+1 := Nat.lt_floor_add_one _
    have he := mul_lt_mul_of_pos_left hu (show 0 < y/z by positivity)
    rw [← mul_assoc,div_mul_cancel₀ _ hz.ne'] at he
    change y/z ≤ ε/2*q at hP
    linarith only [hP,he]
  have hs' := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hs
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn),Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ hp
  change ((t:ℝ)+1)*scale 2 n*q ≤ _
  linarith only [mul_le_mul_of_nonneg_right h₀ hr,
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right hs'.le hp.le]

theorem priority_bound (m : ℕ) (hy : 0 < y) (hz : 0 < z) (he : 0 < ε) :
    ∀ᶠ n in atTop, norm m n (count (maskSize y n) (m+1) (cutoff 2 z n)) ≤
      unitCost m y z+ε := by
  let f := fun x : ℝ => z*(y/z+x)^(m+1)/(m+1).factorial
  have hc : Continuous f := by unfold f;fun_prop
  have hf : f 0 = unitCost m y z := by simp [f,unitCost]
  have hq : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,h⟩ := (hq.and ((hc.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).eventually_lt_const (show f 0 < unitCost m y z+ε by linarith))).exists
  filter_upwards [class_size hy hz hx,(scale_top (le_refl 2)).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with n hs hr hn
  apply le_trans _ h.le
  let q := cutoff 2 z n
  let t := maskSize y n/q+1
  let r := scale 2 n
  have hq' : (q:ℝ)/r ≤ z := (div_le_iff₀ hr).mpr (Nat.floor_le (by positivity))
  have h₁ : ((t.choose (m+1)):ℝ) ≤ (t:ℝ)^(m+1)/(m+1).factorial := Nat.choose_le_pow_div _ _
  have hd : 0 ≤ (t:ℝ)*r/n := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le) (by positivity)
  rw [norm,count,Nat.cast_mul]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg q))
      (pow_nonneg hr.le m)) (by positivity : 0 ≤ (n:ℝ)^(m+1))).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul hq' (pow_le_pow_left₀ hd hs (m+1)) (pow_nonneg hd _) hz.le) (fact_pos _).le)
  change (q:ℝ)*((t:ℝ)^(m+1)/_)*r^m/(n:ℝ)^(m+1) ≤ _
  have hr' : 0 < r := hr
  rw [div_pow,mul_pow,pow_succ r]
  field_simp
  exact le_rfl

end
end Typical.Buckets

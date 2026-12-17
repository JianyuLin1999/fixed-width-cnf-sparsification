import PriorityBound

/-!
# Sufficient constants, including equality and nonconvergent budgets
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j h t M s p k J D K Q : ℕ} {X Y B P A : Point n} {H : Graph n 2}
variable {u v w y z γ c d a b x e ε η δ : ℝ}
variable {pieces : ℕ → ℕ} {err : ℕ → ℝ}


def bias (y : ℝ) := y/(y-1/2)

def sufficientCost (m : ℕ) (y : ℝ) :=
  thinned m * y^(m+1)*(Real.log (bias y)/Real.log 2)^m

theorem Available.weaken (hc : Available m pieces c) (hd : d ≤ c) :
    Available m pieces d :=
  fun t ht => hc t (ht.trans_le hd)

theorem Available.of_limit (h : Tendsto (fun n => norm m n (pieces n)) atTop (𝓝 c)) :
    Available m pieces c :=
  fun _ ht => (h.eventually_const_lt ht).mono fun _ h' => h'.le

theorem available_ceil (m : ℕ) (c : ℝ) : Available m (pieceCount m c) c := by
  intro t ht
  filter_upwards [eventually_gt_atTop (0:ℕ),(scale_top (le_refl 2)).eventually_gt_atTop 0]
    with n hn hr
  apply ht.le.trans
  rw [norm,le_div_iff₀ (by positivity),← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem priority_values (hm : 1 ≤ m) (hy : 1/2 < y) :
    ∃ z, 0 < z ∧ cost m y z = sufficientCost m y ∧
      tableFraction m y z = Links.ratio (m+1) := by
  have hp : 0 < y := by linarith
  have ht : 1 < bias y := (one_lt_div (by linarith : 0 < y-1/2)).mpr (by linarith)
  have hb := Real.log_pos ht
  have hl := Links.log2_pos
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let z := Real.log 2 / (m*Real.log (bias y))
  have hz : 0 < z := by unfold z;positivity
  have hmask : FirstWindow.mask (z*m) = (y-1/2)/y := by
    have he : -Real.log 2 / (z*m) = -Real.log (bias y) := by
      unfold z
      field_simp
    rw [FirstWindow.mask,he,Real.exp_neg,Real.exp_log (one_pos.trans ht),bias,inv_div]
  refine ⟨z,hz,?_,?_⟩
  · rw [cost_simplify _ _ hz]
    unfold sufficientCost thinned constant z
    rw [div_pow,div_pow,mul_pow]
    field_simp
  rw [tableFraction,hmask,show 1-y+y*((y-1/2)/y) = 1/2 by field_simp;ring]
  have heq : (1:ℝ)/2*Links.ratio m = Links.ratio (m+1) := by
    unfold Links.ratio
    rw [pow_succ]
    ring
  rw [heq,max_self]

theorem prioritized (hm : 1 ≤ m) (hy : 1/2 < y) (hy' : y ≤ 1)
    (hc : Available m pieces (sufficientCost m y))
    (hM : ∀ᶠ n : ℕ in atTop, pieces n ≤ n^(m+1))
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 pieces err (Links.ratio (m+1)^2) := by
  obtain ⟨z,hz,hs,ht⟩ := priority_values hm hy
  rw [← hs] at hc
  have hu := priority_upper hm (by linarith : 0 < y) hy' hz hc (he.mono fun _ h => h.1)
  rw [ht] at hu
  exact ⟨power_lower _ hM hd he,hu⟩

theorem explicit_priority (hm : 1 ≤ m) (hy : 1/2 < y) (hy' : y ≤ 1)
    (hc : sufficientCost m y ≤ c)
    (hd : δ < 1) (he : ∀ᶠ n in atTop, 0 ≤ err n ∧ err n ≤ δ) :
    Sharp 2 (pieceCount m c) err (Links.ratio (m+1)^2) := by
  have ht : 1 < bias y := (one_lt_div (by linarith : 0 < y-1/2)).mpr (by linarith)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hp : 0 < y := by linarith
  have h : 0 < c := lt_of_lt_of_le (by
    have := Real.log_pos ht
    have := Links.log2_pos
    unfold sufficientCost thinned density constant
    positivity) hc
  apply prioritized hm hy hy' ((available_ceil m c).weaken hc) _ hd he
  filter_upwards [(vanishing_fraction hm h).eventually_lt_const (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop (0:ℕ)] with n hs hn
  have hh := (div_lt_one (by positivity : 0 < (n:ℝ)^(m+1))).mp hs
  exact_mod_cast hh.le

end
end Typical.Buckets

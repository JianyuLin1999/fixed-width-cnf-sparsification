import PackingRates

/-!
# The discarded mass is negligible simultaneously on the upper layers
-/
namespace Typical.Packing
open Finset Face Signal Escape Moments Extensions Induced Filter
open scoped Classical Topology
noncomputable section
variable {n k j m : ℕ} {A B C β γ η : ℝ}

theorem cap_size (hg : 0 ≤ γ) (hg' : γ ≤ 2)
    (hr : 0 ≤ scale k n) (hj : j ≤ cutoff k γ n) : (j:ℝ) ≤ 2*scale k n :=
  (Nat.cast_le.mpr hj).trans ((Nat.floor_le (mul_nonneg hg hr)).trans
    (mul_le_mul_of_nonneg_right hg' hr))

theorem prune_cost (hk : 2 ≤ k) (hη : 0 < η) (A : ℝ) :
    ∃ b : ℕ, ∀ᶠ n in atTop, ∀ j : ℕ, (j:ℝ) ≤ 2*scale k n →
      2^(b+1)/(varianceRate (scale k n)*Real.exp (η*scale k n)^b)*(j.choose k:ℝ) ≤
        price A (scale k n) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (A/η)
  have hg : 0 < (b:ℝ)*η-A := sub_pos.mpr ((div_lt_iff₀ hη).mp hb)
  refine ⟨b,?_⟩
  filter_upwards [margin hk hg (2^(b+1)*2^k) (4+k),
    (scale_top hk).eventually_gt_atTop 0] with n he hr j hj
  apply (mul_le_mul_of_nonneg_left (choose_budget hj)
    (show 0 ≤ 2^(b+1)/(varianceRate (scale k n)*Real.exp (η*scale k n)^b)
      from div_nonneg (by positivity) (mul_nonneg (variance_pos hr).le (by positivity)))).trans
  rw [varianceRate,inv_mul_eq_div,div_div_eq_mul_div,← Real.exp_nat_mul,price,div_mul_eq_mul_div]
  rw [div_le_iff₀ (by positivity),← Real.exp_add]
  rw [show -(A*scale k n)+(b:ℝ)*(η*scale k n) = ((b:ℝ)*η-A)*scale k n by ring]
  rw [pow_add] at he
  exact le_trans (by ring_nf; exact le_rfl) he

def threshold (k : ℕ) (A : ℝ) (n j : ℕ) := price A (scale k n)*ideal n k 0 j
def cap (k : ℕ) (η : ℝ) (n j : ℕ) := Real.exp (η*scale k n)*ideal n k k (j-k)

theorem prune_whp (hk : 2 ≤ k) (hb : 0 < β) (hb' : β < 1)
    (hg : 1 < γ) (hg' : γ ≤ 2) (h : divided k β γ < k)
    (hη : 0 < η) (A : ℝ) :
    WHP k (fun n H => ∀ j, k ≤ j → j ≤ cutoff k γ n →
      ((discarded H j (cap k η n j)).card:ℝ) ≤ threshold k A n j) := by
  obtain ⟨b,ht⟩ := prune_cost hk hη A
  have hg₀ : 0 < γ := by linarith
  have hl := light_whp hk hg₀ hg' h (b+1) (fun _ => k) (by
    filter_upwards [((scale_top hk).const_mul_atTop hb).eventually_ge_atTop (k:ℝ),
      (scale_top hk).eventually_ge_atTop 0] with n ha hr
    exact ⟨ha,Nat.le_floor (ha.trans (mul_le_mul_of_nonneg_right (hb'.trans hg).le hr))⟩)
  apply hl.mono
  filter_upwards [ht,(scale_top hk).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with
    n he hr hn H hH j hj hj'
  have hp : 0 < scale k n := by linarith
  have hd := discarded_light hn (variance_pos hp) (variance_low hr) (hH j hj')
    (Real.exp_pos (η*scale k n))
  rw [Nat.add_sub_of_le hj] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (he j (cap_size hg₀.le hg' hp.le hj'))
    (ideal_pos hn _ _ _).le)

theorem few_local (hk : 2 ≤ k) (hC : 0 < C) (hA : A < C*γ)
    {f d x : ℝ} (hf : 0 ≤ f) (hd : 0 ≤ d)
    (hx : Real.exp (f*x)*(d+Real.exp (-f)) ≤ Real.exp (-C*k)) :
    ∀ᶠ n in atTop, ∀ R : Graph n k, (R.card:ℝ) ≤ d*n.choose k →
      load (localSets R (anchor k k γ n) x) (edges n k) ≤
        threshold k A n (anchor k k γ n)/4 := by
  obtain ⟨B,hB,hB'⟩ := exists_between hA
  have hb : B/C < γ := (div_lt_iff₀ hC).mpr (by linarith)
  filter_upwards [anchor_lower hk (by omega : 0 < k) hb,
    larger_price hk hB (show (0:ℝ) < 1/4 by norm_num),
    eventually_gt_atTop (0:ℕ)] with n ha hp hn R hr
  apply (local_load (by omega : 0 < k) hf hd hr (blocks k k γ n) hx).trans
  have hh : B*scale k n ≤ C*(anchor k k γ n:ℝ) := by
    rw [div_mul_eq_mul_div] at ha
    linarith [(div_le_iff₀ hC).mp ha]
  have he := (Real.exp_le_exp.mpr (neg_le_neg hh)).trans hp
  apply (mul_le_mul_of_nonneg_right he (ideal_pos hn k 0 (anchor k k γ n)).le).trans_eq
  unfold threshold
  ring

end
end Typical.Packing

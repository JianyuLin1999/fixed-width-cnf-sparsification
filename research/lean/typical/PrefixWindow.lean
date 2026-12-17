import PrefixCount

/-!
# Moving a near-clique obstruction to the middle layers
-/
namespace Typical.Moments
open Finset Extensions Signal Face Induced Filter
open scoped Classical Topology
noncomputable section
variable {n k p : ℕ} {A B C β γ ε : ℝ}

theorem price_pos (A r : ℝ) : 0 < price A r := Real.exp_pos _

theorem dilation_window (hk : 2 ≤ k) (h : A < B) :
    ∃ b : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      dilation b (varianceRate (scale k n)) (price B (scale k n)) (Real.exp (η*scale k n)) ≤
      price A (scale k n) / 16 := by
  let η := (B-A)/2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (A/η)
  have hf : 0 < B-η-A := by unfold η; linarith
  have hg : 0 < (b:ℝ)*η-A := sub_pos.mpr ((div_lt_iff₀ hη).mp hb)
  refine ⟨b,η,hη,?_⟩
  filter_upwards [margin hk hf 32 0, margin hk hg (32 * 2^(b+1)) 4,
    (scale_top hk).eventually_gt_atTop 0] with n h₁ h₂ hr
  let r := scale k n
  have ha : price B r * Real.exp (η*r) ≤ price A r / 32 := by
    rw [le_div_iff₀ (by norm_num),mul_comm _ 32]
    rw [pow_zero,mul_one] at h₁
    apply (mul_le_mul_of_nonneg_right h₁
      (mul_pos (price_pos B r) (Real.exp_pos (η*r))).le).trans_eq
    unfold r price
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hb' : 2^(b+1) / (varianceRate r * Real.exp (η*r)^b) ≤ price A r / 32 := by
    unfold varianceRate
    have hr' : 0 < r := hr
    rw [inv_mul_eq_div,div_div_eq_mul_div,← Real.exp_nat_mul,price]
    rw [div_le_div_iff₀ (by positivity) (by norm_num),← Real.exp_add]
    rw [show -(A*r)+(b:ℝ)*(η*r) = ((b:ℝ)*η-A)*r by ring]
    exact le_trans (by ring_nf; exact le_rfl) h₂
  change price B r * Real.exp (η*r) + _ ≤ price A r / 16
  linarith

def Middle (k p : ℕ) (A ε β γ C : ℝ) (n : ℕ) (H : Graph n k) : Prop :=
  ∀ D : Graph n k, ¬ thick p C D →
    ∀ j, anchor k p β n ≤ j → j ≤ cutoff k γ n →
      ((nearLayer H D j (limit A ε (scale k n))).card:ℝ) ≤
        price A (scale k n)/8 * (layer j H).card

theorem middle_whp (hk : 2 ≤ k) (hp : k ≤ p) (hA : 0 < A) (he : 0 < ε)
    (hb : 0 < β) (hb' : β < 1) (hg : 1 < γ) (hg' : γ ≤ 2) (h : divided k β γ < k)
    (hC : A < C*β) :
    WHP k (Middle k p A ε β γ C) := by
  obtain ⟨B,hB,hB'⟩ := exists_between hC
  obtain ⟨b,η,_,hη⟩ := dilation_window hk hB
  have ha := scarce_whp hk hp hA he hb hb' (hA.trans hB) hB'
  have hg₀ : 0 < γ := by linarith
  have hu := plentiful_whp hk hg₀ hg' ((divided_small k hb.le hg₀.le).trans_lt h)
  have hl := anchor_light hk hb (hb'.trans hg) hg' h p (b+1)
  apply WHP.mono ((ha.and hu).and hl)
  filter_upwards [hη,(scale_top hk).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with
    n hd hr hn H hh D hD j hj hj'
  have hi := hh.1.1 D hD
  have hs := hh.1.2 j hj'
  have hx := hh.2 j hj'
  have hv : 0 < varianceRate (scale k n) := variance_pos (by linarith)
  have h₀ := prefix_bound (by omega) hn hv (variance_low hr)
    (Real.exp_pos (η*scale k n)) hx hi
  rw [Nat.add_sub_of_le hj] at h₀
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_right hd (ideal_pos hn _ _ _).le).trans
  unfold Plentiful at hs
  linarith [mul_le_mul_of_nonneg_left hs (price_pos A (scale k n)).le]

end
end Typical.Moments

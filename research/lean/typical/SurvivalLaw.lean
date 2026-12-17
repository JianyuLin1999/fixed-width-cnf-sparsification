import InsertionError

/-!
# A deterministic lower bound for avoidance in a family of large sets
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a d : ℝ}

theorem expected_rate (hn : 0 < n) (ha : Uniform A j) (hi : i < j) (ha' : 0 ≤ a)
    (hj : t ≤ j) (ht : h ≤ t) (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    tip A i (fun X _ => val F X * cost H F h X) ≤
      a*law A i (val F)+bill j t^2*d := by
  rw [← tip_before ha hi,← tip_mul,← sub_le_iff_le_add',← tip_sub]
  let b := bill j t
  have he := mul_le_mul_of_nonneg_left hl (sq_nonneg b)
  rw [← avg_mul] at he
  apply le_trans _ he
  apply avg_mono
  intro B hb
  refine avg_le (mul_nonneg (sq_nonneg _) (flag_nn _)) fun v _ => ?_
  refine avg_le (mul_nonneg (sq_nonneg _) (flag_nn _)) fun X hX => ?_
  have hx := (mem_powersetCard.mp hX).1.trans (erase_subset _ _)
  dsimp only
  by_cases hf : Free F X
  · rw [val,flag_yes hf,one_mul,mul_one]
    by_cases hh : Light H F h a B
    · rw [flag_no (not_not.mpr hh),mul_zero]
      exact sub_nonpos.mpr (hh X hx hf)
    rw [flag_yes hh,mul_one]
    have hx' := (card_le_card hx).trans_eq (ha _ hb)
    have hc : cost H F h X ≤ b^2 := (capped hn hx' ht hj H F v).1
    exact (sub_le_self _ ha').trans hc
  rw [val,flag_no hf,zero_mul,mul_zero,sub_self]
  exact mul_nonneg (sq_nonneg _) (flag_nn _)

theorem step_law (hn : 0 < n) (hr : Ranked h F) (hh : 0 < h)
    (ha : Uniform A j) (hi : i < j) (ha' : 0 ≤ a) (ha'' : a ≤ 1/2)
    (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u+h ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    (1-a)*law A i (val F)-10*bill j t^4*d ≤ law A (i+1) (val F) := by
  have he := (le_abs_self _).trans (long_bias hn hr hh ha hi ha' ha'' hd hm hj ht hu hl)
  simp only [bias,mul_sub] at he
  rw [tip_sub] at he
  have hc := expected_rate hn ha hi ha' hj (by omega) hl
  have h : law A i (val F) - law A (i+1) (val F) ≤
      tip A i (fun X v => val F X * hits F h X v) := by
    rw [← tip_before ha hi,← tip_next ha hi,← tip_sub]
    apply tip_mono ha hi
    intro X _ v _
    unfold val
    by_cases hf : Free F X
    · rw [flag_yes hf,one_mul]
      by_cases hv : Free F (insert v X)
      · rw [flag_yes hv,sub_self]; exact hits_nn _ _ _ _
      rw [flag_no hv,sub_zero]; exact hit_of_blocked hr hf hv
    rw [flag_no hf,zero_mul]
    linarith [flag_nn (Free F (insert v X))]
  linarith [mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bill_one j t) (show 2 ≤ 4 by decide)) hd]

theorem survives (hn : 0 < n) (hr : Ranked h F) (hh : 0 < h)
    (ha : Uniform A j) (hne : A.Nonempty) (ha' : 0 ≤ a) (ha'' : a ≤ 1/2)
    (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u+h ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    ((1-a)^j - j*(10*bill j t^4*d))*A.card ≤ ((A.filter (Free F)).card:ℝ) := by
  let e := 10*bill j t^4*d
  have he : 0 ≤ e := by unfold e; positivity
  have h (i : ℕ) (hi : i ≤ j) : (1-a)^i - i*e ≤ law A i (val F) := by
    induction i with
    | zero => rw [law_empty hne,val,flag_yes hr.empty]; simp
    | succ i ih =>
      apply le_trans _ (step_law hn hr hh ha hi ha' ha'' hd hm hj ht hu hl)
      rw [pow_succ,Nat.cast_succ]
      change _ ≤ (1-a)*_ - e
      linarith [mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ 1-a by linarith),
        mul_nonneg ha' (mul_nonneg (Nat.cast_nonneg i) he)]
  have hv := h j le_rfl
  rw [law_full ha,avg] at hv
  unfold val at hv
  simpa only [flag_sum] using (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hne))).mp hv

end
end Typical.Survival

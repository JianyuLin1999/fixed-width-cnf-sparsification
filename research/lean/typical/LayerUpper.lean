import LayerShape

/-!
# Simultaneous first-moment bound for every layer
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k n j : ℕ} {x y z γ ε : ℝ} {H : Graph n k}

def Moderate (H : Graph n k) : Prop :=
  ∀ j ∈ range (n+1), ((layer j H).card:ℝ) ≤ (n:ℝ)^3*expected n k j

theorem moderate_one (hn : 1 ≤ n) (k j : ℕ) (h : j ≤ n) :
    prob (fails (fun H : Graph n k => ((layer j H).card:ℝ) ≤ (n:ℝ)^3*expected n k j)) ≤
      1/(n:ℝ)^3 := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < expected n k j :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos h)) (by positivity)
  let B := (n:ℝ)^3*expected n k j
  let bad := fails (fun H : Graph n k => ((layer j H).card:ℝ) ≤ B)
  have hh (H : Graph n k) (hH : H ∈ bad) : B ≤ ((layer j H).card:ℝ) := by
    have hi : ¬((layer j H).card:ℝ) ≤ B := mem_fails.mp hH
    exact (not_le.mp hi).le
  have hu := Trials.markov bad (fun H : Graph n k => ((layer j H).card:ℝ))
    (fun _ => by positivity) hh
  rw [first_moment] at hu
  have heq : (space n k * expected n k j) / space n k = expected n k j :=
    mul_div_cancel_left₀ _ (space_pos n k).ne'
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hp 3) hv)
  apply hu.trans
  rw [show (2:ℝ)^(Fintype.card (Edge n k)) = space n k from rfl,heq,one_div,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem succ_sq (hn : 2 ≤ n) : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
  have hh : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith

theorem moderate_whp (k : ℕ) : WHP k (fun _ H => Moderate H) := by
  apply WHP.of_exponential (f:=fun n : ℕ => Real.log n)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply (all_tests (range (n+1))
    (fun j H => ((layer j H).card:ℝ) ≤ (n:ℝ)^3*expected n k j)
    (fun j hj => moderate_one (by omega : 1 ≤ n) k j (Nat.le_of_lt_succ (mem_range.mp hj)))).trans
  have hp : 0 < (n:ℝ) := by positivity
  rw [card_range,Nat.cast_add,Nat.cast_one,Real.exp_neg,Real.exp_log hp]
  apply (mul_le_mul_of_nonneg_right (succ_sq hn) (by positivity : 0 ≤ 1/(n:ℝ)^3)).trans_eq
  field_simp

theorem count_slices (S : Finset (Point n)) :
    (S.card:ℝ) = ∑ j ∈ range (n+1), ((slice j S).card:ℝ) := by
  have hm (X) (_ : X ∈ S) : X.card ∈ range (n+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    simpa using card_le_univ X
  have hh := sum_fiberwise_of_maps_to (g:=fun X : Point n => X.card) hm (fun _ => (1:ℝ))
  simpa only [Trim.slice,sum_const,nsmul_eq_mul,mul_one] using hh.symm

theorem first_bound (hk : 2 ≤ k) (hn : 2 ≤ n) (hr : 0 < scale k n)
    (hs : (k:ℝ)+5 ≤ ε*scale k n) (hm : Moderate H)
    {S : Finset (Point n)} (hS : S ⊆ solutions (edges n k) H)
    (hz : ∀ X ∈ S, shape k (lowerPoint k n X.card) ≤ z) :
    (S.card:ℝ) ≤ sizeExp k (z+ε) n := by
  let bound := Real.exp (z*speed k n+k*Real.log n)
  have hp : 0 < (n:ℝ) := by positivity
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hv : 0 < bound := Real.exp_pos _
  have he (j) (hj : j ∈ range (n+1)) : ((slice j S).card:ℝ) ≤ (n:ℝ)^3*bound := by
    by_cases h : (slice j S).Nonempty
    · obtain ⟨X,hx⟩ := h
      have ht : slice j S ⊆ layer j H := by
        intro Y hy
        exact mem_filter.mpr ⟨hS (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
      apply ((Nat.cast_le.mpr (card_le_card ht)).trans (hm _ hj)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (expected_shape hk (by omega) hr j).trans
      apply Real.exp_le_exp.mpr
      have hX := hz X (mem_filter.mp hx).1
      rw [(mem_filter.mp hx).2] at hX
      exact add_le_add (mul_le_mul_of_nonneg_right hX (mul_nonneg hr.le hl)) le_rfl
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity
  rw [count_slices]
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_right (succ_sq hn) (by positivity : 0 ≤ (n:ℝ)^3*bound)).trans
  rw [← mul_assoc,← pow_add,show (n:ℝ)^(2+3:ℕ) = Real.exp (5*Real.log n) by
    simpa only [Real.exp_log hp,Nat.cast_ofNat] using (Real.exp_nat_mul (Real.log n) 5).symm]
  unfold bound
  rw [← Real.exp_add,sizeExp,Real.exp_le_exp]
  unfold speed
  linarith only [mul_le_mul_of_nonneg_right hs hl]

end
end Typical.Profile

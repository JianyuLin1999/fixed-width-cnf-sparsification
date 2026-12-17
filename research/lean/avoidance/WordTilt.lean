import WordDense

/-!
# Checking the explicit sample-size conditions
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

theorem odds_scale (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s)
    (hh : t ≤ b*s) : odds t ≤ Real.exp (1+b) * odds s := by
  have h₁ : odds t ≤ Real.exp t * t := by
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg t) (Real.exp_pos t).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    unfold odds
    linarith
  have h₂ : b*s ≤ Real.exp b * odds s := by
    apply mul_le_mul _ _ hs (Real.exp_pos _).le
    · linarith [Real.add_one_le_exp b]
    · unfold odds
      linarith [Real.add_one_le_exp s]
  rw [Real.exp_add,mul_assoc]
  exact h₁.trans (mul_le_mul (Real.exp_le_exp.mpr ht') (hh.trans h₂) ht (Real.exp_pos _).le)

theorem pair_ok (h : 4 * a ≤ b * t) :
    a * Real.exp (b * (-t / 2)) ≤ 1/2 := by
  rw [show b * (-t/2) = -(b*t/2) by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (b*t/2)]

theorem size_half [Nontrivial J] : 2 * size ι J ≤ Fintype.card (ι → J) := by
  have hd : 2 ≤ (Fintype.card J:ℝ) := by exact_mod_cast show 2 ≤ Fintype.card J from Fintype.one_lt_card
  unfold size
  rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (Fintype.card (ι → J)))]

theorem ready [Nontrivial J] (hm : 2 ≤ Fintype.card ι) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hk : 32*Fintype.card (ι × J) ≤ size ι J*t) : Ready ι J t := by
  have h₁ := size_half (ι:=ι) (J:=J)
  have h₂ := mul_le_mul_of_nonneg_left ht' (show 0 ≤ size ι J by unfold size; positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ ht
  have ha := Nat.cast_nonneg (α:=ℝ) (Fintype.card (ι × J))
  have hn : (Fintype.card (ι × J):ℝ) ≤ Fintype.card (ι → J) := by linarith
  refine ⟨hm,by exact_mod_cast hn,ht,pair_ok (by linarith),?_⟩
  apply le_trans (tilt_small _ ht (show 0 ≤ t/4 by positivity) (show (0:ℝ) ≤ 1+4 by norm_num)
    (odds_scale ht ht' (by positivity) (by linarith)) _)
  rw [card_univ,Real.exp_le_exp]
  linarith

end
end Flagship.Containers.Routing.Sprinkle.Words

import Misses

/-!
# Exponential moment including every admissible damaged record
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


theorem seed_total (hk : 0 < k) (hg : 0 < g) (hp : (plans k d w).Nonempty) :
    ((flags k d w l).card:ℝ) ≤ ∑ m ∈ seeds k d g w l, fee (Sum.inl m) := by
  have hh : ((Fintype.card (Digits k g w)):ℝ)*(digitFee k g)^w = norm k g ^ w := by
    have he : Fintype.card (Digits k g w) = (g^k)^w := by simp [Digits,Digit]
    rw [he,Nat.cast_pow,Nat.cast_pow,← mul_pow,digitFee,mul_div_cancel₀ _ (by positivity)]
  have h₁ : (1:ℝ) ≤ norm k g := by
    have h := norm_pos hk g
    unfold norm at h ⊢
    exact_mod_cast (Nat.cast_pos.mp h : 1 ≤ (partials k g).card)
  have h₂ : (1:ℝ) ≤ (plans k d w).card := by exact_mod_cast card_pos.mpr hp
  simp only [seeds,fee,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,card_univ]
  rw [mul_assoc,mul_assoc,hh]
  exact le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le h₂ (one_le_pow₀ h₁))

theorem penalty_moment (h : Shape k d w k)
    (D : Finset (Core k d (choices d k))) :
    let Ω := modes k d (choices d k) w (copies d k)
    ∑ m ∈ Ω, fee m * penalty D m ≤
      Real.exp (6-Side.portion D/2*w)*Robust.mass fee Ω := by
  let g := choices d k
  let l := copies d k
  let U := ∑ m ∈ seeds k d g w l, fee (Sum.inl m)
  have hp : ((flags k d w l).card:ℝ) ≤ U :=
    seed_total h.kp (choices_pos _ _) (plans_nonempty h.fit h.room.wp)
  have hu : 0 ≤ U := (Nat.cast_nonneg _).trans hp
  have hi : ∑ Z ∈ wounds k d g w l, fee (Sum.inr Z) * penalty D (Sum.inr Z) ≤
      Real.exp (-(w:ℝ))*U := by
    simp only [fee,penalty,survives,card_empty,Nat.cast_zero,neg_zero,
      Real.exp_zero,sum_const,nsmul_eq_mul,mul_one]
    have he := (Nat.cast_le (α:=ℝ) |>.mpr (card_filter_le (spoiled k d g w l k)
      (fun Z => label Z = ∅))).trans h.small_loss
    rw [mul_comm]
    exact he.trans (mul_le_mul hp (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le hu)
  have hb := budget_error (portion_bounds D).1 (portion_bounds D).2 w
  dsimp only
  rw [modes,Robust.mass,sum_disjSum,sum_disjSum]
  apply (add_le_add (seed_penalty h.kp h.room h.fit D) hi).trans
  rw [← add_mul]
  exact mul_le_mul hb (le_add_of_nonneg_right (sum_nonneg fun _ _ => fee_nn _))
    hu (Real.exp_pos _).le

end
end Robust.Explicit

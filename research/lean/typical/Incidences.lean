import Chernoff

/-!
# A finite second moment inequality uniform in a test family

The witness set can be chosen after the incidence system is known.
Only cardinalities of rows and of intersections of two rows enter.
-/
namespace Typical.Incidences
open Finset Trials
open scoped Classical
noncomputable section
variable {V I : Type*} [DecidableEq V]
variable {T F : Finset V} {R : I → Finset V} {C : Finset I} {q M e a : ℝ}

def visits (C : Finset I) (R : I → Finset V) (x : V) : ℝ :=
  ∑ i ∈ C, if x ∈ R i then 1 else 0

theorem count (T : Finset V) (C : Finset I) (R : I → Finset V) :
    ∑ x ∈ T, visits C R x = ∑ i ∈ C, ((T ∩ R i).card:ℝ) := by
  simp only [visits]
  rw [sum_comm]
  simp only [sum_boole,filter_mem_eq_inter]

theorem count_pairs (hs : ∀ i ∈ C, R i ⊆ T) :
    ∑ x ∈ T, visits C R x ^ 2 = ∑ i ∈ C, ∑ j ∈ C, ((R i ∩ R j).card:ℝ) := by
  simp only [visits,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ x, (if x ∈ R i then (1:ℝ) else 0) * (if x ∈ R j then 1 else 0) =
      if x ∈ R i ∩ R j then 1 else 0 := by
    intro x
    by_cases hx : x ∈ R i <;> simp [hx]
  simp_rw [h,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr
    (show R i ∩ R j ⊆ T from inter_subset_left.trans (hs i hi))]

structure System (T : Finset V) (C : Finset I) (R : I → Finset V) (q M e : ℝ) : Prop where
  inside : ∀ i ∈ C, R i ⊆ T
  parent : (T.card:ℝ) ≤ (1+e)*M
  child : ∀ i ∈ C, Around e (q*M) (R i).card
  pair : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ((R i ∩ R j).card:ℝ) ≤ (1+e)*(q^2*M)

theorem System.total (h : System T C R q M e) :
    (1-e) * (C.card*q) * M ≤ ∑ x ∈ T, visits C R x := by
  rw [count]
  have hrow (i) (hi : i ∈ C) : (1-e)*(q*M) ≤ ((T ∩ R i).card:ℝ) := by
    rw [inter_eq_right.mpr (h.inside i hi)]
    exact (h.child i hi).1
  apply le_trans _ (sum_le_sum hrow)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem System.squares (h : System T C R q M e) (he : 0 ≤ e) (he' : e ≤ 1)
    (hq : 0 ≤ q) (hm : 0 ≤ M) :
    ∑ x ∈ T, visits C R x ^ 2 ≤ 2*(C.card*q)*M + (1+e)*(C.card*q)^2*M := by
  classical
  rw [count_pairs h.inside]
  have hrow (i) (hi : i ∈ C) : ∑ j ∈ C, ((R i ∩ R j).card:ℝ) ≤
      2*q*M + C.card*((1+e)*(q^2*M)) := by
    have hj (j) (hj : j ∈ C) : ((R i ∩ R j).card:ℝ) ≤
        (if i = j then 2*q*M else 0) + (1+e)*(q^2*M) := by
      by_cases hne : i = j
      · subst j
        rw [if_pos rfl,inter_self]
        have hl : 0 ≤ (1+e)*(q^2*M) := by positivity
        linarith [(h.child i hi).2,mul_le_mul_of_nonneg_right he' (show 0 ≤ q*M by positivity)]
      rw [if_neg hne,zero_add]
      exact h.pair i hi j hj hne
    refine (sum_le_sum hj).trans_eq ?_
    rw [sum_add_distrib,sum_ite_eq,if_pos hi,sum_const,nsmul_eq_mul]
  apply (sum_le_sum hrow).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

theorem System.centered (h : System T C R q M e) (he : 0 ≤ e) (he' : e ≤ 1)
    (hq : 0 ≤ q) (hm : 0 ≤ M) :
    ∑ x ∈ T, (visits C R x - C.card*q)^2 ≤
      (2*(C.card*q) + 4*e*(C.card*q)^2)*M := by
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
  have hs : 0 ≤ C.card*q := by positivity
  have hb := mul_le_mul_of_nonneg_right h.total hs
  have hc := mul_le_mul_of_nonneg_right h.parent (sq_nonneg (C.card*q))
  linarith [h.squares he he' hq hm]

theorem System.large_deviation (h : System T C R q M e) (he : 0 ≤ e) (he' : e ≤ 1)
    (hq : 0 ≤ q) (hm : 0 < M) (ha : 0 < a) (hs : 16*e ≤ a^2)
    (hf : F ⊆ T) (hrow : ∀ i ∈ C, a*q*M + q*F.card ≤ ((F ∩ R i).card:ℝ)) :
    a^2 * (C.card * q) ≤ 8 := by
  let u := (C.card:ℝ)*q
  have hu : 0 ≤ u := by unfold u; positivity
  let f := fun x => visits C R x - u
  have hlow : a*u*M ≤ ∑ x ∈ F, f x := by
    unfold f u
    rw [sum_sub_distrib,count,sum_const,nsmul_eq_mul]
    have hh := sum_le_sum hrow
    rw [sum_const,nsmul_eq_mul] at hh
    linarith
  have hf' : (F.card:ℝ) ≤ 2*M := by
    have ht := (show (F.card:ℝ) ≤ T.card from Nat.cast_le.mpr (card_le_card hf)).trans h.parent
    linarith [mul_le_mul_of_nonneg_right he' hm.le]
  have hhi : (∑ x ∈ F, f x)^2 ≤ 2*M*((2*u+4*e*u^2)*M) := by
    have hc := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
    have hz : (∑ x ∈ F, f x^2) ≤ ∑ x ∈ T, f x^2 :=
      sum_le_sum_of_subset_of_nonneg hf (fun x _ _ => sq_nonneg _)
    exact hc.trans (mul_le_mul hf' (hz.trans (h.centered he he' hq hm.le))
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hpow := (pow_le_pow_left₀ (show 0 ≤ a*u*M by positivity) hlow 2).trans hhi
  change a^2*u ≤ 8
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu,mul_zero]; norm_num
  apply le_of_mul_le_mul_right _ (show 0 < u*M^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ u^2*M^2 by positivity)]

end
end Typical.Incidences

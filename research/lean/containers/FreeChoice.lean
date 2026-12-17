import SupportSum

/-!
# A choice of a single union with both charges under control
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


theorem log_mean {I : Type*} {S : Finset I} {g f : I → ℝ} {Z : ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) (hZ : 0 < Z)
    (he : ∑ i ∈ S, f i * Real.exp (g i) ≤ (∑ i ∈ S, f i) * Z) :
    ∑ i ∈ S, f i * g i ≤ ∑ i ∈ S, f i * Real.log Z := by
  have hh : ∀ i ∈ S, f i * (g i - Real.log Z + 1) ≤ f i * Real.exp (g i) / Z := by
    intro i hi
    rw [mul_div_assoc, ← Real.exp_log hZ, Real.log_exp, ← Real.exp_sub]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hf i hi)
  have hx := sum_le_sum hh
  rw [← sum_div] at hx
  have he' := hx.trans ((div_le_iff₀ hZ).mpr he)
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib] at he'
  linarith

def ratio (H : Graph V) (q : V → ℝ) (t : ℝ) : ℝ :=
  book H q (12+t) / book H q 4

/-- The order of quantifiers matters. One union must pay for its own
vertices, all the long tails and the entire next-stage bill. -/
theorem select (hr : ∀ E ∈ H, E.card ≤ r) (hq : ∀ v, 0 ≤ q v) (ht : 0 ≤ t) :
    ∃ X ∈ hull H, X.card / (2:ℝ) + price q (big H r X) +
      Real.log (book (small H r X) q t) ≤ Real.log (ratio H q t) := by
  let f := monomial q 4
  have hpos : 0 < book H q 4 := lt_of_lt_of_le zero_lt_one (book_one hq (by norm_num) H)
  have hz : 0 < ratio H q t :=
    div_pos (zero_lt_one.trans_le (book_one hq (by positivity) H)) hpos
  let g := fun X : Finset V => (X.card : ℝ) + Real.log (book (small H r X) q t)
  have he : ∑ X ∈ hull H, f X * Real.exp (g X) ≤ (∑ X ∈ hull H, f X) * ratio H q t := by
    change _ ≤ book H q 4 * (_ / book H q 4)
    rw [mul_div_cancel₀ _ hpos.ne']
    refine le_trans (le_of_eq ?_) (cushion H r hq ht)
    refine sum_congr rfl fun X _ => ?_
    rw [show g X = _ from rfl]
    unfold g
    rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le (book_one hq ht _))]
  have hm := log_mean (fun X _ => mono_nn hq (by norm_num : (0:ℝ) ≤ 4) X) hz he
  let d := fun X : Finset V => X.card / (2:ℝ) + price q (big H r X) +
    Real.log (book (small H r X) q t)
  have hd : ∑ X ∈ hull H, f X * d X ≤ ∑ X ∈ hull H, f X * Real.log (ratio H q t) := by
    refine le_trans ?_ hm
    have hh := long_cost hr hq
    unfold d f g
    simp only [mul_add, sum_add_distrib]
    have heq : ∀ Y : Finset V, monomial q 4 Y * Y.card =
        2 * (monomial q 4 Y * (Y.card/2)) := by intro Y; ring
    simp_rw [heq, ← mul_sum]
    linarith
  by_contra! h
  apply (not_lt_of_ge hd)
  apply sum_lt_sum
  · exact fun X hx => mul_le_mul_of_nonneg_left (h X hx).le (mono_nn hq (by norm_num) X)
  · refine ⟨∅, empty_in _, mul_lt_mul_of_pos_left (h _ (empty_in _)) ?_⟩
    simp [f,monomial]

end
end Flagship.Containers.Fragments

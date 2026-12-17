import LightReserve

/-!
# Allowing a test family unrelated to the avoided family
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}

theorem regroup_mixed (hs : r+h ≤ t) (hx : X.card = i) (v : Fin n) :
    trunc F r X * bias H G h X v =
    ∑ W ∈ short (min (t+1) (i+1)) X, test H G h (coeff F r) W v := by
  rw [bias_eq,mul_sum]
  have he (Y) (hy : Y ∈ short h X) :
      trunc F r X * mark H G Y v = ∑ W ∈ short (min (t+1) (i+1)) X,
        if Y ∈ short h W then coeff F r W Y * mark H G Y v else 0 := by
    rw [short_group hs hx hy,sum_mul]
    simp only [ite_mul,zero_mul]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun W hw => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (short_mono (mem_short.mp hw).1)]
  rfl

theorem polynomial_mixed (ha : Uniform A j) (hi : i < j) (hd : 0 ≤ d)
    (hm : Mixed H A h t d) (ht : r+h ≤ t) (F : Finset (Point n)) :
    |tip A i (fun X v => trunc F r X*bias H G h X v)| ≤ bill j t * d := by
  let g := test H G h (coeff F r)
  have hb : tip A i (fun X v => trunc F r X*bias H G h X v) =
      ∑ s ∈ range (min (t+1) (i+1)), tip A i (fun X v => ∑ W ∈ X.powersetCard s, g W v) := by
    rw [← tip_sum]
    refine tip_congr ha hi fun X hx v _ => ?_
    rw [regroup_mixed ht hx,short_sum]
  rw [hb]
  apply (abs_sum_le_sum_abs _ _).trans
  apply bill_pay (fun s hs => by have := mem_range.mp hs; omega) hd
  intro s hs
  have h' := mem_range.mp hs
  have he : |tip A s g| ≤ 4^s*d := hm s (by omega) G _ _ (by positivity)
    (fun X hx Y _ => (coeff_bound F r X Y).trans_eq (by rw [hx]))
  rw [smaller g ha hi (by omega),abs_mul,Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose _ hi.le)) he
    (abs_nonneg _) (Nat.cast_nonneg _)
theorem cross_bias (hn : 0 < n) (hr : Ranked h F) (hh : 0 < h)
    (ha : Uniform A j) (hi : i < j) (ha' : 0 ≤ a) (ha'' : a ≤ 1/2)
    (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u+h ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    |tip A i (fun X v => val F X * bias H G h X v)| ≤ 9*bill j t^4*d := by
  let p := fun B => ¬Light H F h a B ∨ witness F h u B
  let b := bill j t
  have hb : 1 ≤ b := bill_one j t
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hw : avg A (fun B => flag (p B)) ≤ 4*b*d :=
    witness_rare hr ha ha' ha'' hd hm hj (by omega) hu hl
  let g := fun X v => val F X * bias H G h X v
  let g' := fun X v => trunc F (h*u) X * bias H G h X v
  have he : |tip A i g - tip A i g'| ≤ 2*b^3 * avg A (fun B => flag (p B)) := by
    rw [← tip_sub,← avg_mul]
    refine tip_control (fun B _ => mul_nonneg (by positivity) (flag_nn _)) ?_
    intro B hB X hx v
    have hx' : X.card ≤ j := (card_le_card hx).trans_eq (ha B hB)
    unfold g g'
    rw [← sub_mul,abs_mul]
    by_cases hP : p B
    · rw [flag_yes hP,mul_one]
      have hh : |val F X - trunc F (h*u) X| ≤ 2*b := by
        apply (abs_sub _ _).trans
        rw [val,abs_of_nonneg (flag_nn _)]
        linarith [flag_le (Free F X),show |trunc F (h*u) X| ≤ b from
          trunc_bill F hx' (by omega)]
      exact (mul_le_mul hh (capped hn hx' (show h ≤ t by omega) hj H G v).2
        (abs_nonneg _) (by positivity)).trans_eq (by unfold b; ring)
    rw [flag_no hP,mul_zero,trunc_eq hr hh hx (fun h => hP (Or.inr h)),sub_self,abs_zero,zero_mul]
  have hg' : |tip A i g'| ≤ b*d := polynomial_mixed ha hi hd hm ht F
  have h := ((abs_sub_abs_le_abs_sub (tip A i g) (tip A i g')).trans he).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  change |tip A i g| ≤ 9*b^4*d
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hb (show (4:ℕ) ≠ 0 by decide)) hd]


end
end Typical.Survival

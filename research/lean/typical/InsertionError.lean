import MarkLift

/-!
# Bounding insertion error on long prefixes from rare high-order differences
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a d : ℝ}

theorem capped (hn : 0 < n) (hx : X.card ≤ j) (ht : h ≤ t) (hj : t ≤ j)
    (H : Graph n 2) (F : Finset (Point n)) (v : Fin n) :
    cost H F h X ≤ bill j t^2 ∧ |bias H F h X v| ≤ bill j t^2 := by
  have hc := short_bill hx (show h ≤ t+1 by omega)
  have hp : 0 ≤ bill j t := zero_le_one.trans (bill_one _ _)
  have he : cost H F h X ≤ bill j t ^ 2 := by
    have hl (Y) (hy : Y ∈ short h X) : freq H F Y ≤ bill j t :=
      (cost_limit hn F (mem_short.mp hy).2).trans (bill_pow ht hj)
    apply (sum_le_sum hl).trans
    rw [sum_const,nsmul_eq_mul,sq]
    exact mul_le_mul_of_nonneg_right hc hp
  have hh : hits F h X v ≤ bill j t ^ 2 := by
    apply (sum_le_sum (s:=short h X) (fun Y _ => flag_le (v ∈ row F Y))).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact hc.trans (le_self_pow₀ (bill_one _ _) (by decide))
  have hb : 0 ≤ cost H F h X := sum_nonneg fun _ _ => freq_nn _ _ _
  exact ⟨he,abs_le.mpr (by unfold bias; constructor <;> linarith [hits_nn F h X v])⟩

theorem tip_control
    {g : Point n → Fin n → ℝ} {p : Point n → ℝ}
    (hp : ∀ B ∈ A, 0 ≤ p B)
    (hg : ∀ B ∈ A, ∀ X ⊆ B, ∀ v : Fin n, |g X v| ≤ p B) :
    |tip A i g| ≤ avg A p := by
  apply (avg_abs _ _).trans
  refine avg_mono fun B hb => ?_
  apply (avg_abs _ _).trans
  refine avg_le (hp B hb) fun v _ => ?_
  apply (avg_abs _ _).trans
  exact avg_le (hp B hb) fun X hx => hg _ hb _
    ((mem_powersetCard.mp hx).1.trans (erase_subset _ _)) _

theorem long_bias (hn : 0 < n) (hr : Ranked h F) (hh : 0 < h)
    (ha : Uniform A j) (hi : i < j) (ha' : 0 ≤ a) (ha'' : a ≤ 1/2)
    (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u+h ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    |tip A i (fun X v => val F X * bias H F h X v)| ≤ 9*bill j t^4*d := by
  let p := fun B => ¬Light H F h a B ∨ witness F h u B
  let b := bill j t
  have hb : 1 ≤ b := bill_one j t
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hw : avg A (fun B => flag (p B)) ≤ 4*b*d :=
    witness_rare hr ha ha' ha'' hd hm hj (by omega) hu hl
  let g := fun X v => val F X * bias H F h X v
  let g' := fun X v => trunc F (h*u) X * bias H F h X v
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
      exact (mul_le_mul hh (capped hn hx' (show h ≤ t by omega) hj H F v).2
        (abs_nonneg _) (by positivity)).trans_eq (by unfold b; ring)
    rw [flag_no hP,mul_zero,trunc_eq hr hh hx (fun h => hP (Or.inr h)),sub_self,abs_zero,zero_mul]
  have hg' : |tip A i g'| ≤ b*d := polynomial ha hi hd hm ht F
  have h := ((abs_sub_abs_le_abs_sub (tip A i g) (tip A i g')).trans he).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  change |tip A i g| ≤ 9*b^4*d
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hb (show (4:ℕ) ≠ 0 by decide)) hd]

end
end Typical.Survival

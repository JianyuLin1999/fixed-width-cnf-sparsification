import MarkedSample

/-!
# A random center followed by a last vertex
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}

theorem centers (b : Point n → ℝ) (hi : i < j) {B : Point n} (hb : B.card = j) :
    avg B (fun v => avg ((B.erase v).powersetCard i) b) = avg (B.powersetCard i) b := by
    have he (v) (hv : v ∈ B) : avg ((B.erase v).powersetCard i) b =
        (∑ S ∈ B.powersetCard i, if v ∉ S then b S else 0)/((j-1).choose i:ℝ) := by
      rw [avg,card_powersetCard,card_erase_of_mem hv,hb,← sum_filter]
      congr 2
      ext S
      simp [subset_erase]
      tauto
    have hp : (0:ℝ) < j.choose i := Nat.cast_pos.mpr (Nat.choose_pos hi.le)
    have hq : (0:ℝ) < (j-1).choose i := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hj : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hc : ((j-1).choose i:ℝ)*j = j.choose i * (↑(j-i:ℕ):ℝ) := by
      have hu := Nat.choose_mul_succ_eq (j-1) i
      rw [Nat.sub_add_cancel (by omega)] at hu
      exact_mod_cast hu
    rw [avg,sum_congr rfl he,← sum_div,div_div,hb,hc,sum_comm,avg,card_powersetCard,hb]
    have hv (S) (hs : S ∈ B.powersetCard i) :
        ∑ v ∈ B, (if v ∉ S then b S else 0) = (↑(j-i:ℕ):ℝ)*b S := by
      obtain ⟨hs,hx⟩ := mem_powersetCard.mp hs
      rw [← sum_filter,← sdiff_eq_filter,sum_const,card_sdiff_of_subset hs,hb,hx,nsmul_eq_mul]
    rw [sum_congr rfl hv,← mul_sum,mul_comm (j.choose i:ℝ)]
    have hp' : (0:ℝ) < ↑(j-i:ℕ) := Nat.cast_pos.mpr (by omega)
    exact mul_div_mul_left _ _ hp'.ne'

theorem center_last (ha : Uniform A j) (hi : i < j) (hr : r ≤ i)
    (f : Point n → Point n → ℝ) :
    law A (i+1) (fun X => avg (X.powersetCard r) fun C => f X C) =
    tip A i (fun X v => avg (X.powersetCard r) fun C => f (insert v X) C) := by
  rw [deleted _ ha hi]
  refine avg_congr fun B _ => avg_congr fun X hx => ?_
  have hc := (mem_powersetCard.mp hx).2
  rw [← centers (f X) (show r < i+1 by omega) hc]
  exact avg_congr fun v hv => avg_congr fun _ _ => by rw [insert_erase hv]

theorem avg_row (p : Point n → Prop) (m : Point n → ℝ) (h r : ℕ) (X : Point n) :
    avg (X.powersetCard r) (fun C => flag (p C) * ∑ Y ∈ short h C, m Y) =
    ∑ Y ∈ short h X, (avg (X.powersetCard r) fun C => flag (p C ∧ Y ⊆ C)) * m Y := by
  have he (C) (hc : C ∈ X.powersetCard r) :
      flag (p C) * ∑ Y ∈ short h C, m Y =
      ∑ Y ∈ short h X, flag (p C ∧ Y ⊆ C) * m Y := by
    rw [mul_sum]
    have hs := (mem_powersetCard.mp hc).1
    apply Eq.trans _ (sum_subset (short_mono (h:=h) hs) (f:=fun Y => flag (p C ∧ Y ⊆ C)*m Y) ?_)
    · refine sum_congr rfl fun Y hy => ?_
      rw [and_iff_left (mem_short.mp hy).1]
    intro Y hy hn
    rw [flag_no (fun he : p C ∧ Y ⊆ C => hn (mem_short.mpr ⟨he.2,(mem_short.mp hy).2⟩)),zero_mul]
  rw [avg_congr he,avg_sum]
  refine sum_congr rfl fun Y _ => ?_
  simp only [avg,← sum_mul,mul_div_right_comm]

end
end Typical.Survival

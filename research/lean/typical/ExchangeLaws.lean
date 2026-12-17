import DeletionLaw

/-!
# Basic identities for a sample with one distinguished element
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}


variable {f g : Point n → Fin n → ℝ} {a : ℝ}

theorem tip_mono (ha : Uniform A j) (hi : i < j)
    (h : ∀ X, X.card = i → ∀ v ∉ X, f X v ≤ g X v) : tip A i f ≤ tip A i g := by
  unfold tip
  refine avg_mono fun B hb => avg_mono fun v hv => avg_mono fun X hx => ?_
  obtain ⟨hs,hx⟩ := mem_powersetCard.mp hx
  have : i < B.card := by rw [ha B hb]; exact hi
  exact h X hx v (fun h => (mem_erase.mp (hs h)).1 rfl)

theorem tip_congr (ha : Uniform A j) (hi : i < j)
    (h : ∀ X, X.card = i → ∀ v ∉ X, f X v = g X v) : tip A i f = tip A i g :=
  le_antisymm (tip_mono ha hi (fun X hx v hv => (h X hx v hv).le))
    (tip_mono ha hi (fun X hx v hv => (h X hx v hv).ge))

theorem tip_add (A : Finset (Point n)) (i : ℕ) (f g : Point n → Fin n → ℝ) :
    tip A i (fun X v => f X v+g X v) = tip A i f + tip A i g := by
  simp only [tip,avg_add]

theorem tip_sub (A : Finset (Point n)) (i : ℕ) (f g : Point n → Fin n → ℝ) :
    tip A i (fun X v => f X v-g X v) = tip A i f - tip A i g := by
  simp only [tip,avg_sub]

theorem tip_mul (A : Finset (Point n)) (i : ℕ) (d : ℝ) (f : Point n → Fin n → ℝ) :
    tip A i (fun X v => d*f X v) = d * tip A i f := by
  simp only [tip,avg_mul]

theorem tip_sum {ι : Type*} (A : Finset (Point n)) (i : ℕ) (K : Finset ι)
    (f : ι → Point n → Fin n → ℝ) :
    tip A i (fun X v => ∑ y ∈ K, f y X v) = ∑ y ∈ K, tip A i (f y) := by
  unfold tip
  simp only [avg_sum]

theorem tip_next (ha : Uniform A j) (hi : i < j) (b : Point n → ℝ) :
    tip A i (fun X v => b (insert v X)) = law A (i+1) b := by
  rw [deleted _ ha hi]
  refine avg_congr fun B _ => avg_congr fun X hx => ?_
  have hn : X.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hx).2]; omega)
  apply Eq.trans _ (avg_const hn (b X))
  exact avg_congr fun v hv => congrArg b (insert_erase hv)

theorem tip_before (ha : Uniform A j) (hi : i < j) (b : Point n → ℝ) :
    tip A i (fun X _ => b X) = law A i b := by
  have h (B : Point n) (hb : B ∈ A) :
      avg B (fun v => avg ((B.erase v).powersetCard i) b) = avg (B.powersetCard i) b := by
    have he (v) (hv : v ∈ B) : avg ((B.erase v).powersetCard i) b =
        (∑ S ∈ B.powersetCard i, if v ∉ S then b S else 0)/((j-1).choose i:ℝ) := by
      rw [avg,card_powersetCard,card_erase_of_mem hv,ha _ hb,← sum_filter]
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
    rw [avg,sum_congr rfl he,← sum_div,div_div,ha _ hb,hc,sum_comm,avg,card_powersetCard,ha _ hb]
    have hv (S) (hs : S ∈ B.powersetCard i) :
        ∑ v ∈ B, (if v ∉ S then b S else 0) = (↑(j-i:ℕ):ℝ)*b S := by
      obtain ⟨hs,hx⟩ := mem_powersetCard.mp hs
      rw [← sum_filter,← sdiff_eq_filter,sum_const,card_sdiff_of_subset hs,ha _ hb,hx,nsmul_eq_mul]
    rw [sum_congr rfl hv,← mul_sum,mul_comm (j.choose i:ℝ)]
    have hp' : (0:ℝ) < ↑(j-i:ℕ) := Nat.cast_pos.mpr (by omega)
    exact mul_div_mul_left _ _ hp'.ne'
  exact avg_congr h

theorem law_mul (A : Finset (Point n)) (i : ℕ) (d : ℝ) (f : Point n → ℝ) :
    law A i (fun X => d*f X) = d * law A i f := by simp only [law,avg_mul]

theorem law_full (ha : Uniform A j) (f : Point n → ℝ) : law A j f = avg A f := by
  refine avg_congr fun B hb => ?_
  rw [← ha B hb,powersetCard_self]
  simp [avg]

theorem law_empty (ha : A.Nonempty) (f : Point n → ℝ) : law A 0 f = f ∅ := by
  simp only [law,powersetCard_zero]
  apply Eq.trans _ (avg_const ha (f ∅))
  exact avg_congr fun _ _ => by simp [avg]

end
end Typical.Survival

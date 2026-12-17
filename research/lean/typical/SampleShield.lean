import SampleMass

/-!
# A small list of arbitrary weighted projections controls all subcenters
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
variable {ι : Type*} {I : Finset ι} {f : ι → Point n}

def marked (I : Finset ι) (f : ι → Point n) (C : Point n) := I.filter fun v => f v ⊆ C

theorem blind_words (I : Finset ι) (f : ι → Point n) (C : Point n) (t : ℕ) :
    (probes t I).filter (fun w => Free (picked f w) C) =
      probes t (I \ marked I f C) := by
  ext w
  simp only [mem_filter,mem_probes,Free,picked,mem_image,mem_univ,true_and,marked]
  constructor
  · rintro ⟨hw,hf⟩ i
    exact mem_sdiff.mpr ⟨hw i,fun h => hf _ ⟨i,rfl⟩ (mem_filter.mp h).2⟩
  rintro hw
  refine ⟨fun i => (mem_sdiff.mp (hw i)).1,?_⟩
  rintro E ⟨i,rfl⟩ h
  exact (mem_sdiff.mp (hw i)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hw i)).1,h⟩)
def blind (I : Finset ι) (f : ι → Point n) (b : ℝ) (C : Point n) (w : Fin t → ι) :=
  b < (marked I f C).card ∧ Free (picked f w) C

theorem blind_rate (I : Finset ι) (f : ι → Point n) (C : Point n) (hb : 0 < b)
    (hj : 1 ≤ j) (ht : 4*j*I.card/b < (t:ℝ)+1) :
    avg (probes t I) (fun w => flag (blind I f b C w)) ≤ Real.exp (-3*j) := by
  by_cases hh : b < (marked I f C).card
  · have hm : marked I f C ⊆ I := filter_subset _ _
    have hn : 0 < I.card :=
      (Nat.cast_pos.mp (hb.trans hh)).trans_le (card_le_card hm)
    simp only [blind,hh,true_and]
    rw [avg,flag_sum,blind_words,card_probes,card_probes,card_sdiff_of_subset hm,
      Nat.cast_pow,Nat.cast_pow,← div_pow]
    exact avoid_bound hn (card_le_card hm) hb hh hj ht
  simp only [blind,hh,false_and,flag_no (not_false)]
  simp [avg,(Real.exp_pos _).le]

def shaded (I : Finset ι) (f : ι → Point n) (G : Finset (Point n)) (b : ℝ) (B : Point n) :=
  ∀ C ⊆ B, Free G C → ((marked I f C).card:ℝ) ≤ b

theorem shield_probe (B : Point n) (hj : 1 ≤ j) (hs : B.card = j) (hb : 0 < b)
    (ht : 4*j*I.card/b < (t:ℝ)+1) :
    avg (probes t I) (fun w => flag (¬shaded I f (picked f w) b B)) ≤
      Real.exp (-2*j) := by
  have hh (w : Fin t → ι) (_ : w ∈ probes t I) :
      flag (¬shaded I f (picked f w) b B) ≤ ∑ C ∈ B.powerset, flag (blind I f b C w) := by
    by_cases h : shaded I f (picked f w) b B
    · rw [flag_no (not_not.mpr h)]
      exact sum_nonneg fun _ _ => flag_nn _
    apply (flag_le _).trans
    unfold shaded at h
    push Not at h
    obtain ⟨C,hc,hf,hg⟩ := h
    have he : blind I f b C w := ⟨hg,hf⟩
    exact (flag_yes he).ge.trans (single_le_sum (f:=fun C => flag (blind I f b C w))
      (fun _ _ => flag_nn _) (mem_powerset.mpr hc))
  apply (avg_mono hh).trans
  rw [avg_sum]
  apply (sum_le_sum (fun C _ => blind_rate I f C hb hj ht)).trans
  rw [sum_const,card_powerset,nsmul_eq_mul,hs,Nat.cast_pow,Nat.cast_ofNat]
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h j)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith


end
end Typical.Survival

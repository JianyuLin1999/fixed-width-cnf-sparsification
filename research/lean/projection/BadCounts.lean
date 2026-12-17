import CodingCost
import ConcreteSide

/-!
# Counting assignments with missing positions
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

theorem adjacent (a n : ℕ) :
    (a+1)^n ≤ a^n + n * (a+1)^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.add_sub_cancel]
    by_cases h : n = 0
    · simp [h]
    have hh : a * (a+1)^(n-1) ≤ (a+1)^n := by
      conv => rhs; rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h),pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    linarith only [Nat.mul_le_mul_left a ih,Nat.mul_le_mul_left n hh]

def incomplete (r d w l : ℕ) : Finset (Flags r d w l) := (flags r d w l)ᶜ

theorem incomplete_card (r d w l : ℕ) :
    (incomplete r d w l).card ≤ Fintype.card (Hidden r d w) *
      (2^l)^(Fintype.card (Hidden r d w)-1) := by
  have hc := card_compl_add_card (flags r d w l)
  rw [flags_card] at hc
  have ht := adjacent (2^l-1) (Fintype.card (Hidden r d w))
  rw [Nat.sub_add_cancel (one_le_pow₀ (by decide))] at ht
  rw [show Fintype.card (Flags r d w l) = (2^l)^Fintype.card (Hidden r d w) by simp [Flags]] at hc
  unfold incomplete
  omega

set_option synthInstance.maxSize 512
def damaged (r d g w l : ℕ) : Finset (Zeros r d g w l) :=
  ((univ : Finset (Guess r d w)) ×ˢ
    (incomplete r d w l ×ˢ (univ : Finset (Marks r d g)))).image fun a =>
      frame a.1 a.2.1 a.2.2

theorem spoiled_sub (hr : 0 < r) :
    spoiled r d g w l k ⊆ damaged r d g w l ∪ Flagship.Projected.small univ k := by
  intro Z h
  obtain ⟨hh,h'⟩ := mem_sdiff.mp h
  rcases base_iff.mp hh with h|h
  · obtain ⟨f,b,m,rfl,hf⟩ := has_code hr h
    by_cases hb : Total b
    · obtain ⟨z,hz,x,he⟩ := reconstruct (hf hb) hb h
      exact (h' (mem_table.mpr ⟨b,flags_iff.mpr hb,z,hz,x,mem_univ _,he.symm⟩)).elim
    refine mem_union_left _ (mem_image.mpr ⟨(f,b,m),?_,rfl⟩)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_compl.mpr (mt flags_iff.mp hb),mem_univ _⟩⟩
  exact mem_union_right _ (Flagship.Projected.mem_small.mpr ⟨subset_univ _,h.le⟩)

theorem damaged_count (r d g w l : ℕ) :
    (damaged r d g w l).card ≤
    (Fintype.card (State r d w))^(Fintype.card (Hidden r d w)) *
      (Fintype.card (Hidden r d w) * (2^l)^(Fintype.card (Hidden r d w)-1) *
        (g+1)^(Fintype.card (Pool r d))) := by
  refine card_image_le.trans ?_
  rw [card_product,card_product,card_univ,card_univ]
  have hs : Fintype.card (Guess r d w) = Fintype.card (State r d w)^Fintype.card (Hidden r d w) := by
    simp [Guess]
  have hm : Fintype.card (Marks r d g) = (g+1)^Fintype.card (Pool r d) := by simp [Marks]
  rw [hs,hm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (incomplete_card _ _ _ _))

end
end Robust.Design

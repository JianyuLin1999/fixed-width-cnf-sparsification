import ForcedBits

/-!
# Inserting tests for overlapping sets of bits

A test succeeds when every one of its requested bits occurs in the host.
Its Laplace factor on success is 1-t. The deficit of a new factor is
exactly the weighted mass of the hosts satisfying its request, times t.
-/
namespace Typical.Dependent
open Finset Trials
open scoped Classical
noncomputable section
variable {E I : Type*} [DecidableEq E] {t : ℝ} {A B : Finset I} {i : I} {F : Finset E}

def damp (r : I → Finset E) (t : ℝ) (A : Finset I) (H : Finset E) : ℝ :=
  ∏ i ∈ A, if r i ⊆ H then 1-t else 1

variable (r : I → Finset E)

theorem damp_pow (A : Finset I) (H : Finset E) (t : ℝ) :
    damp r t A H = (1-t)^(Trials.successes A r H).card := by
  rw [← prod_const,Trials.successes,prod_filter]
  rfl

theorem damp_nn (ht : t ≤ 1) (A : Finset I) (H : Finset E) : 0 ≤ damp r t A H := by
  rw [damp_pow]
  exact pow_nonneg (sub_nonneg.mpr ht) _

theorem damp_anti (ht : 0 ≤ t) (ht' : t ≤ 1) (A : Finset I)
    (G H : Finset E) (hs : G ⊆ H) : damp r t A H ≤ damp r t A G := by
  apply prod_le_prod
  · intro i _
    split <;> linarith
  intro i _
  split_ifs with h g g
  · exact le_rfl
  · exact sub_le_self _ ht
  · exact False.elim (h (g.trans hs))
  · exact le_rfl

theorem damp_mono (ht : 0 ≤ t) (ht' : t ≤ 1) (h : B ⊆ A) (H : Finset E) :
    damp r t A H ≤ damp r t B H := by
  apply prod_le_prod_of_subset_of_le_one h
  · intro i _
    split <;> linarith
  intro i _ _
  split <;> linarith

theorem damp_fixed (h : ∀ i ∈ B, Disjoint (r i) F)
    (H U : Finset E) (hu : U ⊆ F) : damp r t B (H \ U) = damp r t B H := by
  refine prod_congr rfl fun i hi => ?_
  have he : r i ⊆ H \ U ↔ r i ⊆ H := by
    refine ⟨fun hr => hr.trans sdiff_subset,fun hr e he =>
      mem_sdiff.mpr ⟨hr he,fun hg => disjoint_left.mp (h i hi) he (hu hg)⟩⟩
  simp only [he]

variable [Fintype E] [DecidableEq I]

theorem insertion (hi : i ∉ A) (F : Finset E) (t : ℝ) :
    ∑ H ∈ hosts F, damp r t (insert i A) H =
      ∑ H ∈ hosts F, damp r t A H - t * ∑ H ∈ hosts (F ∪ r i), damp r t A H := by
  have he : hosts (F ∪ r i) = (hosts F).filter (r i ⊆ ·) := by
    ext
    simp [union_subset_iff]
  rw [he,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun H _ => ?_
  rw [damp,prod_insert hi]
  unfold damp
  split <;> ring

theorem deficit (ht : 0 ≤ t) (ht' : t ≤ 1) (h : B ⊆ A) (F : Finset E) :
    ∑ H ∈ hosts F, damp r t B H - t * ∑ i ∈ A \ B,
      ∑ H ∈ hosts (F ∪ r i), damp r t B H ≤ ∑ H ∈ hosts F, damp r t A H := by
  suffices ∀ C : Finset I, Disjoint C B →
      ∑ H ∈ hosts F, damp r t B H - t * ∑ i ∈ C,
        ∑ H ∈ hosts (F ∪ r i), damp r t B H ≤ ∑ H ∈ hosts F, damp r t (C ∪ B) H by
    simpa only [sdiff_union_of_subset h] using this (A \ B) sdiff_disjoint
  intro C
  induction C using Finset.induction_on with
  | empty => simp
  | @insert i C hi ih =>
    intro hd
    obtain ⟨hb,hd'⟩ := disjoint_insert_left.mp hd
    rw [sum_insert hi,insert_union,insertion r (show i ∉ C ∪ B by simp [hi,hb]),mul_add,
      add_comm (t * _),← sub_sub]
    exact sub_le_sub (ih hd') (mul_le_mul_of_nonneg_left
      (sum_le_sum fun H _ => damp_mono r ht ht' subset_union_right H) ht)

end
end Typical.Dependent

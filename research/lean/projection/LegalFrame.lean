import OneSlot

/-!
# Characterization of legal configurations after freezing the inactive masks
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


theorem proper_solution (hk : 0 < k) {m : Mode k d g w l} (hm : m ∈ modes k d g w l)
    {a : Masks (Fin w) k} (ha : proper a) : output m a ∈ solutions k d g w l := by
  rcases m with m|Z
  · have hz := seed_plan (inl_mem_disjSum.mp hm)
    rw [output,assemble,solutions,mem_filter,build_labels hk hz]
    refine ⟨base_iff.mpr (Or.inl (build_ok hz _ _)),eq_empty_of_forall_notMem ?_⟩
    intro v hv
    obtain ⟨i,_,he⟩ := active_mem.mp hv
    apply ha i
    apply eq_univ_of_forall
    intro j
    by_contra hn
    simpa [wordsOf,reveal,hn,lift] using congrFun he j
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (inr_mem_disjSum.mp hm)
  exact mem_filter.mpr ⟨(mem_sdiff.mp h₁).1,h₂⟩

theorem local_failure {m : Mode k d g w l} (hm : m ∈ modes k d g w l) :
    FullFails (live m) (output m) (solutions k d g w l) := by
  intro a i hi he hz
  rcases m with m|Z
  · have hv : (m.2.1 i,m.2.2 i) ∈ label (output (Sum.inl m) a) := by
      refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
      rw [output,reveal_at (inl_mem_disjSum.mp hm),he]
      exact mem_univ _
    rw [(mem_filter.mp hz).2] at hv
    exact notMem_empty _ hv
  exact notMem_empty _ hi

theorem wt_legal [Fintype I] (a : Masks I k) :
    wt (legal g) a = if proper a then wt (pay g) a else 0 := by
  by_cases ha : proper a
  · rw [if_pos ha]
    exact prod_congr rfl fun i _ => if_neg (ha i)
  rw [if_neg ha,wt]
  unfold proper at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  exact prod_eq_zero (mem_univ i) (by simp [legal,hi])

theorem active_value (m : Mode k d g w l) (a : Masks (Fin w) k) :
    activeFee m a = if frozen (live m) a then wt (pay g) a else 0 := by
  cases m
  · simp [activeFee,frozen,live]
  simp [activeFee,wt_legal,frozen,live,proper]
  congr 1


end
end Robust.Explicit

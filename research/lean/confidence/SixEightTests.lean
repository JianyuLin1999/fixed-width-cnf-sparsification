import SixInject
import SixTournament

/-!
# Eight pairwise disjoint unit tests on thirteen labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

namespace Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Axes P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

omit [DecidableEq V] c in
theorem present (h : w ∉ holes P M) : ∃ i ∈ P, word M i = w := by
  have ht : w ∈ P.image (word M) := by
    by_contra h'
    exact h (mem_sdiff.mpr ⟨mem_univ _,h'⟩)
  exact mem_image.mp ht

theorem eight (he : P.card = 13) : 8 ≤ a.β P + a.z P := by
  obtain ⟨t,ht,hc⟩ := Schedule.plan (holes P M) (by rw [c.holes_size,he])
  let X (r : Fin 4 × Bool) := if r.2 then P \ M r.1 else M r.1
  let W (r : Fin 4 × Bool) := if r.2 then t r.1 else univ \ t r.1
  have hx (r) : a.row P (X r) := by
    unfold X
    split
    · exact (a.mem_sides.mp (c.wide.opp (c.mem r.1))).1
    exact (a.mem_sides.mp (c.mem r.1)).1
  have hw (r) : W r ∉ holes P M := by
    unfold W
    split
    · exact (ht _).2.1
    exact (ht _).2.2
  choose u hu using fun r => present (hw r)
  have h₁ (r) : u r ∉ X r := by
    have h₁ : r.1 ∈ t r.1 := (ht _).1
    unfold X
    split
    · next h => simp [← mem_word (i:=u r) (M:=M),(hu r).2,W,h,h₁]
    next h => simp [← mem_word (i:=u r) (M:=M),(hu r).2,W,h,h₁]
  have h₂ (r s) (h : r ≠ s) : u r ∈ X s ∨ u s ∈ X r := by
    have rule (r s) : u r ∈ X s ↔
        if s.2 then s.1 ∉ W r else s.1 ∈ W r := by
      unfold X
      split
      · rw [mem_sdiff,← mem_word,(hu r).2,and_iff_right (hu r).1]
      rw [← mem_word,(hu r).2]
    rw [rule,rule]
    obtain ⟨d,b⟩ := r
    obtain ⟨e,f⟩ := s
    by_cases hn : d = e
    · subst e
      cases b <;> cases f <;> first | exact (h rfl).elim | simp [W,(ht d).1]
    have he' := hc d e hn
    cases b <;> cases f <;> simp [W,he'] <;> tauto
  have h₃ := a.allocate univ X (fun r => {u r}) (fun r _ => hx r)
    (fun r _ => singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(hu r).1,h₁ r⟩))
    (n:=1) (by decide) (fun _ _ => card_singleton _) (by
      intro R _
      have h (r) :
          (if Disjoint (X r) R then ({u r} ∩ R).card else 0) =
          if pays (X r) (u r) R then 1 else 0 := by
        by_cases ht : u r ∈ R
        · simp [inter_eq_left.mpr (singleton_subset_iff.mpr ht),pays,ht]
        have hd : Disjoint ({u r} : Finset I) R := by simp [ht]
        simp [disjoint_iff_inter_eq_empty.mp hd,pays,ht]
      simp_rw [h]
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine card_le_one.mpr fun r hr s hs => ?_
      obtain ⟨_,hd,hu'⟩ := mem_filter.mp hr
      obtain ⟨_,hd',hv⟩ := mem_filter.mp hs
      by_contra hn
      rcases h₂ r s hn with h|h
      · exact disjoint_left.mp hd' h hu'
      exact disjoint_left.mp hd h hv)
  simpa using h₃

end Axes

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

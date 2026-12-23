import SoftTrigger

/-!
# Assigning each uncovered edge to one eligible witness
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def Serves (X S E : Finset V) : Prop :=
  S.card ≤ E.card ∧ (2 ≤ (S \ X).card ∧ S \ X ⊆ E ∨ E = S)

theorem select (he : E ∈ H) (X : Finset V) :
    ∃ S ∈ H, First H X S ∧ Serves X S E := by
  by_cases hn : 2 ≤ (E \ X).card
  · let K := H.filter fun S => 2 ≤ (S \ X).card ∧ S \ X ⊆ E
    have hk : E ∈ K := mem_filter.mpr ⟨he,hn,sdiff_subset⟩
    obtain ⟨S,hS,hmin⟩ := exists_min_image K card ⟨E,hk⟩
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hS
    exact ⟨S,h,fun F hf hn' hs => hmin F (mem_filter.mpr ⟨hf,hn',hs.trans h₂⟩),
      hmin E hk,.inl ⟨h₁,h₂⟩⟩
  · refine ⟨E,he,?_,le_rfl,.inr rfl⟩
    intro F _ hn' hs
    exact (hn (hn'.trans (card_le_card hs))).elim

theorem cool (hs : Serves X S E) (h : Disjoint E (hot f W X)) :
    Disjoint S (hot f W X) := by
  rcases hs.2 with h'|rfl
  · refine disjoint_left.mpr fun v hv h₁ => ?_
    by_cases hx : v ∈ X
    · have hi := (mem_filter.mp h₁).2
      rw [insert_eq_of_mem hx,sub_self] at hi
      exact (not_le.mpr (Real.log_pos (by norm_num : (1:ℝ) < 3))) hi
    exact disjoint_left.mp h (h'.2 (mem_sdiff.mpr ⟨hv,hx⟩)) h₁
  · exact h

theorem dispatch (hb : Based H W) (hl : Light H x) (hx : 0 ≤ x) (he : E ∈ H)
    (h : Disjoint E (hot (energy H x) W X)) :
    ∃ S ∈ H, OpenAt (energy H x) X S ∧ Serves X S E := by
  obtain ⟨S,hS,hf,hs⟩ := select he X
  exact ⟨S,hS,open_first hl hx hf (hb S hS).2 (cool hs h),hs⟩

end
end Flagship.Containers.Routing.Soft

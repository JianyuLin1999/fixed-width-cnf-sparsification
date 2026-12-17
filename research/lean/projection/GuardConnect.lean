import GuardBuild

/-!
# A tight path to one of the terminal edges suffices
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}


def Closed (H B : Finset (Finset V)) : Prop :=
  ∀ E ∈ H, ∀ U ∈ B, ∀ v : V, U ⊆ insert v E → E ∈ B

def Spans (H A : Finset (Finset V)) := ∀ B, A ⊆ B → Closed H B → H ⊆ B

omit [Fintype V] in
theorem join_one (ha : Anchored H (insert E A) f) (hv : v ∉ E)
    (hu : U ∈ A) (hs : U ⊆ insert v E) :
    Anchored H A (Function.update f E v) := by
  refine ⟨(subset_insert _ _).trans ha.1,?_,?_⟩
  · intro P hP
    by_cases he : P = E
    · subst P; simpa using hv
    rw [Function.update_of_ne he]
    exact ha.2.1 P hP
  intro Z hz hA
  have hn : ¬ E ⊆ Z := by
    intro he
    have h : v ∈ Z := by simpa using hz E (ha.1 (mem_insert_self E _)) he
    exact hA U hu (hs.trans (insert_subset h he))
  apply ha.2.2 Z
  · intro P hP hp
    have he : P ≠ E := fun hh => hn (hh ▸ hp)
    simpa [he] using hz P hP hp
  · simpa only [forall_mem_insert] using And.intro hn hA

theorem orient [Nonempty V] {A : Finset (Finset V)} (ha : A ⊆ H) (hs : Spans H A)
    (hu : ∀ E ∈ H, E.card = k) (hk : k < Fintype.card V) :
    ∃ f, Anchored H A f := by
  by_cases hh : H ⊆ A
  · have hv : ∀ E ∈ H, ∃ v : V, v ∉ E := by
      intro E hE
      by_contra! he
      have h : univ ⊆ E := fun v _ => he v
      exact hk.not_ge (by simpa [hu E hE] using card_le_card h)
    choose! f hf using hv
    exact ⟨f,ha,hf,fun Z _ h E hE => h E (hh hE)⟩
  have hn : ¬ Closed H A := fun h => hh (hs A Subset.rfl h)
  unfold Closed at hn
  push Not at hn
  obtain ⟨E,hE,U,hU,v,hv,he⟩ := hn
  have ha' := insert_subset hE ha
  have hs' : Spans H (insert E A) := fun B hb => hs B ((subset_insert _ _).trans hb)
  have ht : A.card < H.card := by
    have h := card_le_card ha'
    rwa [card_insert_of_notMem he] at h
  have hv' : v ∉ E := by
    intro h
    rw [insert_eq_of_mem h] at hv
    have he' := eq_of_subset_of_card_le hv (by rw [hu E hE,hu U (ha hU)])
    exact he (he' ▸ hU)
  obtain ⟨f,hf⟩ := orient ha' hs' hu hk
  exact ⟨_,join_one hf hv' hU hv⟩
termination_by H.card - A.card
decreasing_by rw [card_insert_of_notMem he]; omega

end
end Robust.Guards

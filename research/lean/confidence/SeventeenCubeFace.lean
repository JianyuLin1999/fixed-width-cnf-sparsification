import SeventeenRows

/-!
# A separating system of three complementary pairs on eight labels
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
noncomputable section
universe v
variable {I : Type v} {Q S : Finset I} {D E : Finset (Finset I)}

structure CubeSix (Q : Finset I) (D : Finset (Finset I)) : Prop where
  size : Q.card = 8
  count : D.card = 6
  halves : ∀ A ∈ D, A ⊆ Q ∧ A.card = 4
  closed : ∀ A ∈ D, Q \ A ∈ D
  sep : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∃ A ∈ D, i ∈ A ∧ j ∉ A

/-- The labels left when the indicated halves are removed. -/
def cubeFace (Q : Finset I) (E : Finset (Finset I)) :=
  Q.filter fun i => ∀ A ∈ E, i ∉ A

theorem CubeSix.three (c : CubeSix Q D)
    (p : Finset I → Prop) [DecidablePred p]
    (h : ∀ A ∈ D, p (Q \ A) ↔ ¬p A) : (D.filter p).card = 3 := by
  have he : (D.filter p).card = (D.filter fun A => ¬p A).card := by
    refine card_bij' (fun A _ => Q \ A) (fun A _ => Q \ A) ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨c.closed A ha,fun hx => (h A ha).mp hx hp⟩
    · intro A ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨c.closed A ha,(h A ha).mpr hp⟩
    · exact fun A ha => Finset.sdiff_sdiff_eq_self (c.halves A (mem_filter.mp ha).1).1
    · exact fun A ha => Finset.sdiff_sdiff_eq_self (c.halves A (mem_filter.mp ha).1).1
  have ht := card_filter_add_card_filter_not (s:=D) p
  rw [←he,c.count] at ht
  omega

/-- A consistent partial choice extends to one side from each pair.
The three chosen sides distinguish the labels, so every word occurs. -/
theorem CubeSix.face (c : CubeSix Q D) (hs : E ⊆ D)
    (hd : ∀ A ∈ E, Q \ A ∉ E) :
    E.card ≤ 3 ∧ (cubeFace Q E).card = 2^(3 - E.card) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by rw [c.size]; decide)
  let p := fun A : Finset I => A ∈ E ∨ (Q \ A ∉ E ∧ i ∈ A)
  have he (A) (ha : A ∈ D) : p (Q \ A) ↔ ¬p A := by
    have h := hd A
    simp only [p,Finset.sdiff_sdiff_eq_self (c.halves A ha).1,mem_sdiff,hi,true_and]
    tauto
  let T := D.filter p
  have ht : T.card = 3 := c.three p he
  have hx : E ⊆ T := fun A ha => mem_filter.mpr ⟨hs ha,Or.inl ha⟩
  refine ⟨(card_le_card hx).trans_eq ht,?_⟩
  let b := fun j : I => T.filter fun A => j ∈ A
  have hb : Set.InjOn b (Q : Set I) := by
    intro j hj k hk hjk
    by_contra hn
    obtain ⟨A,ha,hj',hk'⟩ := c.sep j hj k hk hn
    by_cases hp : p A
    · have hh : A ∈ b j := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hj'⟩
      exact hk' (mem_filter.mp (hjk ▸ hh : A ∈ b k)).2
    have hh : Q \ A ∈ b k := mem_filter.mpr ⟨mem_filter.mpr
      ⟨c.closed A ha,(he A ha).mpr hp⟩,mem_sdiff.mpr ⟨hk,hk'⟩⟩
    exact (mem_sdiff.mp (mem_filter.mp (hjk.symm ▸ hh : Q \ A ∈ b j)).2).2 hj'
  have hall : Q.image b = T.powerset := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ =>
      mem_powerset.mpr (filter_subset _ _)) ?_
    rw [card_image_of_injOn hb,card_powerset,ht,c.size]
    decide
  suffices (cubeFace Q E).card = (T \ E).powerset.card by
    rwa [card_powerset,card_sdiff_of_subset hx,ht] at this
  refine card_bij (fun j _ => b j) ?_ ?_ ?_
  · intro j hj
    refine mem_powerset.mpr fun A ha => ?_
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨ha,fun h' => (mem_filter.mp hj).2 A h' h⟩
  · exact fun _ hj _ hk => hb (mem_filter.mp hj).1 (mem_filter.mp hk).1
  · intro R hr
    have hu : R ∈ Q.image b := by
      rw [hall]
      exact mem_powerset.mpr ((mem_powerset.mp hr).trans sdiff_subset)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    refine ⟨j,mem_filter.mpr ⟨hj,fun A ha h => ?_⟩,rfl⟩
    exact (mem_sdiff.mp (mem_powerset.mp hr (mem_filter.mpr ⟨hx ha,h⟩))).2 ha

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

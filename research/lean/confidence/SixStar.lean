import SixPeak
import SixDiagonal

/-!
# Projecting incident squares to distinct pairs of neighbors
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

namespace Flats
variable {a : Six V I} (b : a.Flats P)
include b

theorem thin (ha : A ∈ a.incident P i) (hc : C ∈ a.incident P i) (hne : A ≠ C) :
    a.row A (A ∩ C) ∧ (A ∩ C).card ≤ 2 := by
  obtain ⟨hr,he,hi⟩ := a.mem_incident.mp ha
  obtain ⟨hs,hf,hj⟩ := a.mem_incident.mp hc
  have t := a.trace hs hr.sub.1 (show (A ∩ C).Nonempty from ⟨i,mem_inter.mpr ⟨hi,hj⟩⟩)
    (fun h => hne (eq_of_subset_of_card_le h (by omega)))
  exact ⟨t,(b.square hr he).short t⟩

theorem private_point (ha : A ∈ a.incident P i) :
    ∃ j ∈ A, i ≠ j ∧ ∀ C ∈ a.incident P i, j ∈ C → A = C := by
  obtain ⟨hr,he,hi⟩ := a.mem_incident.mp ha
  obtain ⟨j,hj,hne,hn,_⟩ := a.diagonal (b.square hr he) hi
  refine ⟨j,hj,hne,fun C hc hj' => ?_⟩
  by_contra he'
  obtain ⟨ht,hm⟩ := b.thin ha hc he'
  have h : ({i,j}:Finset I) ⊆ A ∩ C := insert_subset
    (mem_inter.mpr ⟨hi,(a.mem_incident.mp hc).2.2⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hj,hj'⟩))
  have h' := eq_of_subset_of_card_le h (by simpa [hne] using hm)
  exact hn (h'.symm ▸ ht)

theorem project (hi : i ∈ P) :
    ∃ (K : Finset I) (N : Finset I → Finset I),
      K.card + (a.incident P i).card = P.card - 1 ∧
      (∀ A ∈ a.incident P i, N A ⊆ K ∧ (N A).card = 2 ∧ N A ⊆ A.erase i) ∧
      (∀ A ∈ a.incident P i, ∀ C ∈ a.incident P i, A ≠ C →
        A ∩ C ⊆ insert i (N A ∩ N C)) := by
  let : Nonempty I := ⟨i⟩
  let D := a.incident P i
  choose! p hp using fun A (ha : A ∈ D) => b.private_point ha
  let K := P.erase i \ D.image p
  let N := fun A : Finset I => A \ {i,p A}
  have hu : Set.InjOn p (D : Set (Finset I)) := by
    intro A ha C hc e
    exact (hp _ ha).2.2 C hc (e.symm ▸ (hp _ hc).1)
  have hs : D.image p ⊆ P.erase i := by
    intro j hj
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨(hp A ha).2.1.symm,(a.mem_incident.mp ha).1.sub.1 (hp A ha).1⟩
  refine ⟨K,N,?_,?_,?_⟩
  · have h := card_le_card hs
    unfold K
    rw [card_sdiff_of_subset hs,card_image_of_injOn hu,card_erase_of_mem hi]
    rw [card_image_of_injOn hu,card_erase_of_mem hi] at h
    exact Nat.sub_add_cancel h
  · intro A ha
    obtain ⟨hr,he,hi'⟩ := a.mem_incident.mp ha
    have ht : N A ⊆ A.erase i := fun _ h => by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
      exact mem_erase.mpr ⟨fun e => h₂ (mem_insert.mpr (Or.inl e)),h₁⟩
    refine ⟨?_,?_,ht⟩
    · intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp (ht hj)
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hr.sub.1 hj'⟩,fun h => ?_⟩
      obtain ⟨C,hc,rfl⟩ := mem_image.mp h
      have he' := (hp _ hc).2.2 A ha hj'
      exact (mem_sdiff.mp hj).2 (by rw [he']; simp)
    have ht' : ({i,p A} : Finset I) ⊆ A :=
      insert_subset hi' (singleton_subset_iff.mpr (hp _ ha).1)
    unfold N
    rw [card_sdiff_of_subset ht',he]; simp [(hp _ ha).2.1]
  intro A ha C hc hne j hj
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
  by_cases h : j = i
  · exact mem_insert.mpr (Or.inl h)
  have hp₁ : j ≠ p A := fun e => hne ((hp _ ha).2.2 C hc (e ▸ h₂))
  have hp₂ : j ≠ p C := fun e => hne.symm ((hp _ hc).2.2 A ha (e ▸ h₁))
  exact mem_insert_of_mem (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₁,by simp [h,hp₁]⟩,
    mem_sdiff.mpr ⟨h₂,by simp [h,hp₂]⟩⟩)

end Flats

/-! ## The number of squares through one point -/

namespace Flats
variable {a : Six V I} (b : a.Flats P)
include b

theorem degree (hi : i ∈ P) :
    (a.incident P i).card ≤ 10 ∧
    (P.card = 12 → (a.incident P i).card ≤ 6 ∧ ((a.incident P i).card = 6 →
      ∃ A ∈ a.incident P i, a.u P A < 1/4)) := by
  let D := a.incident P i
  obtain ⟨K,N,hk,hn,hc⟩ := b.project hi
  have hin : Set.InjOn N (D : Set (Finset I)) := by
    intro A ha B hb he
    by_contra h
    have hs : insert i (N A) ⊆ A ∩ B := by
      refine insert_subset (mem_inter.mpr ⟨(a.mem_incident.mp ha).2.2,
        (a.mem_incident.mp hb).2.2⟩) ?_
      apply subset_inter
      · exact (hn _ ha).2.2.trans (erase_subset _ _)
      rw [he]
      exact (hn _ hb).2.2.trans (erase_subset _ _)
    have ht := (card_le_card hs).trans (b.thin ha hb h).2
    have hne : i ∉ N A := fun h => (mem_erase.mp ((hn _ ha).2.2 h)).1 rfl
    rw [card_insert_of_notMem hne,(hn _ ha).2.1] at ht
    omega
  have hsub : D.image N ⊆ K.powersetCard 2 := by
    intro S hs
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
    exact mem_powersetCard.mpr ⟨(hn _ ha).1,(hn _ ha).2.1⟩
  have ht := card_le_card hsub
  rw [card_image_of_injOn hin,card_powersetCard] at ht
  have h₄ : K.card ≤ 4 → D.card ≤ 6 :=
    fun h => ht.trans ((Nat.choose_le_choose 2 h).trans (by decide))
  have hp := b.high
  change K.card + D.card = _ at hk
  change D.card ≤ 10 ∧ (P.card = 12 → D.card ≤ 6 ∧ (D.card = 6 → _))
  refine ⟨by by_contra! h; have := h₄ (by omega);omega,fun he => ⟨?_,?_⟩⟩
  · by_contra! h
    exact (not_le.mpr h) (h₄ (by omega))
  intro he'
  obtain ⟨S,hs,T,ht',hd⟩ := separate_pairs
    ((card_image_of_injOn hin).trans he') (show K.card ≤ 5 by omega)
    (fun _ h => (mem_powersetCard.mp (hsub h)).1)
    (fun _ h => (mem_powersetCard.mp (hsub h)).2)
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ht'
  have hne : A ≠ B := by
    rintro rfl
    have ht : N A = ∅ := disjoint_self.mp hd
    have h := (hn A ha).2.1
    rw [ht,card_empty] at h
    omega
  have hl := hc A ha B hb hne
  rw [disjoint_iff_inter_eq_empty.mp hd] at hl
  obtain ⟨hr,heA,hiA⟩ := a.mem_incident.mp ha
  have e : A ∩ B = {i} := Subset.antisymm hl (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨hiA,(a.mem_incident.mp hb).2.2⟩))
  have t := (b.thin ha hb hne).1
  rw [e] at t
  have hu : a.u P B ≤ a.u A {i} := by
    rw [a.trace_u hr.sub.1 t]
    exact a.inc fun R _ h => by rw [h,e]
  have d := b.square hr heA
  exact ⟨B,hb,by linarith only [hu,d.price,d.point hiA]⟩

end Flats

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

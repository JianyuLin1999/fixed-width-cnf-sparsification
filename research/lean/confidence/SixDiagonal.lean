import SixClasses

/-!
# A missing diagonal and its opposite on four points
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

theorem star (A : Finset I) (hi : i ∈ A) :
    (∑ j ∈ A.erase i, a.u A {i,j}) ≤ a.β A := by
  have hin : Set.InjOn (fun j => ({i,j} : Finset I)) (A.erase i : Set I) := by
    intro j hj k _ he
    change ({i,j} : Finset I) = {i,k} at he
    have : j ∈ ({i,k} : Finset I) := he ▸ (show j ∈ ({i,j} : Finset I) by simp)
    exact mem_singleton.mp ((mem_insert.mp this).resolve_left (mem_erase.mp hj).1)
  rw [← sum_image (f:=a.u A) hin,a.class_sum,a.total_omitted hi]
  apply a.inc
  intro R _ hr
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  simp

theorem diagonal (b : a.Square A) (hi : i ∈ A) :
    ∃ j ∈ A, i ≠ j ∧ ¬a.row A {i,j} ∧ ¬a.row A (A \ {i,j}) := by
  have h : ∃ j ∈ A, i ≠ j ∧ ¬a.row A {i,j} := by
    by_contra! hn
    have h₁ : 3 * (3 - a.z A) ≤ a.β A := by
      refine le_trans ?_ (a.star A hi)
      have h₂ : (∑ _j ∈ A.erase i, (3 - a.z A)) ≤ ∑ j ∈ A.erase i, a.u A {i,j} := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact (b.edge (hn j hj hne.symm) (by simp [Ne.symm hne])).le
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,b.size] at h₂
      norm_num at h₂
      linarith only [h₂]
    have h₂ := a.maximum (A:=A) (b:=2) (fun _ hr => b.short hr)
    rw [b.size] at h₂
    push_cast at h₂
    linarith only [h₁,h₂,b.price]
  obtain ⟨j,hj,hne,hn⟩ := h
  refine ⟨j,hj,hne,hn,fun hc => ?_⟩
  have hs : ({i,j}:Finset I) ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  have he : (A \ {i,j}).card = 2 := by rw [card_sdiff_of_subset hs,b.size];simp [hne]
  have ht := b.opposite hc he
  rw [Finset.sdiff_sdiff_eq_self hs] at ht
  exact hn ht

/-! ## Six distinct pairs on at most five elements have a disjoint pair -/

theorem separate_pairs {D : Finset (Finset I)} (hc : D.card = 6)
    (hk : K.card ≤ 5) (hs : ∀ A ∈ D, A ⊆ K) (he : ∀ A ∈ D, A.card = 2) :
    ∃ A ∈ D, ∃ B ∈ D, Disjoint A B := by
  by_contra! hn
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp (hn A hA B hB)
  obtain ⟨j,ej⟩ := card_eq_one.mp (show (A.erase i).card = 1 by
    rw [card_erase_of_mem hi,he _ hA])
  obtain ⟨k,ek⟩ := card_eq_one.mp (show (B.erase i).card = 1 by
    rw [card_erase_of_mem hj,he _ hB])
  have ea : A = {i,j} := by rw [← ej,insert_erase hi]
  have eb : B = {i,k} := by rw [← ek,insert_erase hj]
  have hjk : j ≠ k := fun h => hne (by rw [ea,eb,h])
  let Z := (K.erase i).image fun l => ({i,l} : Finset I)
  have hu : D ⊆ insert {j,k} Z := by
    intro R hr
    by_cases hi' : i ∈ R
    · obtain ⟨l,el⟩ := card_eq_one.mp (show (R.erase i).card = 1 by
        rw [card_erase_of_mem hi',he _ hr])
      have hl : l ∈ R.erase i := by simp [el]
      have hl' := mem_erase.mp hl
      exact mem_insert_of_mem (mem_image.mpr
        ⟨l,mem_erase.mpr ⟨hl'.1,hs R hr hl'.2⟩,by rw [← el,insert_erase hi']⟩)
    have rj : j ∈ R := by
      have t := hn A hA R hr
      rw [ea] at t
      simpa [hi'] using t
    have rk : k ∈ R := by
      have t := hn B hB R hr
      rw [eb] at t
      simpa [hi'] using t
    exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le
      (insert_subset rj (singleton_subset_iff.mpr rk)) (by simp [he _ hr,hjk])).symm)
  have ht := (card_le_card hu).trans (card_insert_le _ _)
  have hz : Z.card ≤ (K.erase i).card := card_image_le
  rw [card_erase_of_mem (hs _ hA hi)] at hz
  omega

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

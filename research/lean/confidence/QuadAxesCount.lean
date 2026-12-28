import QuadAxesLift

/-!
# Separation and the minimum number of coordinate sides
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

variable {A B C X Y : Finset I}

theorem QuadLow.has_side (a : QuadLow W w f T Q) (hi : i ∈ Q) :
    ∃ A ∈ quadAll f Q, i ∈ A := by
  obtain ⟨A,ha,he⟩ := a.exists_eight
  have h := mem_quadAll.mpr ⟨ha,he⟩
  by_cases ht : i ∈ A
  · exact ⟨A,h,ht⟩
  exact ⟨Q \ A,a.compl A h,mem_sdiff.mpr ⟨hi,ht⟩⟩

theorem QuadLow.distinguish (a : QuadLow W w f T Q) (i) (hi : i ∈ Q) (j)
    (_hj : j ∈ Q) (hne : i ≠ j) : ∃ A ∈ quadAll f Q, i ∈ A ∧ j ∉ A := by
  obtain ⟨A,ha,h⟩ := a.has_side hi
  by_cases ht : j ∈ A
  · obtain ⟨D,d,c⟩ := a.local_axes ha
    obtain ⟨B,hb,hi',hj'⟩ := c.sep i h j ht hne
    obtain ⟨C,hc,hc'⟩ := a.lift ha (d.half B hb).1 (d.half B hb).2
    rw [←hc'] at hi' hj'
    exact ⟨C,hc,(mem_inter.mp hi').2,fun hh => hj' (mem_inter.mpr ⟨ht,hh⟩)⟩
  exact ⟨A,ha,h,ht⟩

theorem QuadLow.lower (a : QuadLow W w f T Q) : 8 ≤ (quadAll f Q).card := by
  obtain ⟨A,ha,he⟩ := a.exists_eight
  have h := mem_quadAll.mpr ⟨ha,he⟩
  obtain ⟨D,d,_⟩ := a.local_axes h
  let K := quadAll f Q
  have hs : D ⊆ (K \ {A,Q \ A}).image (fun B => A ∩ B) := by
    intro B hb
    obtain ⟨hr,hb'⟩ := d.half B hb
    obtain ⟨C,hc,hc'⟩ := a.lift h hr hb'
    refine mem_image.mpr ⟨C,mem_sdiff.mpr ⟨hc,?_⟩,hc'⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · rw [inter_self] at hc'
      rw [←hc',he] at hb'
      omega
    rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right] at hc'
    rw [←hc',card_empty] at hb'
    omega
  have hu := (card_le_card hs).trans card_image_le
  have hd : A ∉ ({Q \ A} : Finset (Finset I)) := by
    obtain ⟨i,hi⟩ := ha.ne
    exact fun hh => (mem_sdiff.mp ((mem_singleton.mp hh) ▸ hi : i ∈ Q \ A)).2 hi
  rw [card_sdiff_of_subset (insert_subset h (singleton_subset_iff.mpr (a.compl A h))),
    card_insert_of_notMem hd,card_singleton,d.size] at hu
  omega

theorem QuadLow.balance (a : QuadLow W w f T Q) (hi : i ∈ Q) :
    2 * (octAway (quadAll f Q) i).card = (quadAll f Q).card := by
  let D := quadAll f Q
  have h : (D.filter fun A => i ∈ A).card = (D.filter fun A => i ∉ A).card := by
    refine card_bij' (fun A _ => Q \ A) (fun A _ => Q \ A) ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha,hm⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨a.compl A ha,fun hh => (mem_sdiff.mp hh).2 hm⟩
    · intro A ha
      obtain ⟨ha,hm⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨a.compl A ha,mem_sdiff.mpr ⟨hi,hm⟩⟩
    · exact fun A ha => Finset.sdiff_sdiff_eq_self
        (mem_quadAll.mp (mem_filter.mp ha).1).1.sub.1
    · exact fun A ha => Finset.sdiff_sdiff_eq_self
        (mem_quadAll.mp (mem_filter.mp ha).1).1.sub.1
  have := card_filter_add_card_filter_not (s:=D) (fun A => i ∈ A)
  change 2 * (D.filter fun A => i ∉ A).card = D.card
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

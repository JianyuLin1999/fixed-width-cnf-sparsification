import SixOffset

/-!
# Three open directions reach at least five present points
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

def spoke (i j l : Fin 4) : Finset Word := {∅,{i},{j},{l},{i,j},{i,l}}

set_option maxHeartbeats 2400000 in
theorem seven_words : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
    (insert ({j,l}:Word) (spoke i j l)).card = 7 ∧
    (insert ({i,j,l}:Word) (spoke i j l)).card = 7 := by decide

theorem five_present {B D : Finset Word} {d : Fin 4}
    (hb : B.card ≤ 2) (ho : ∅ ∈ D)
    (h : ∀ w ∈ D, ∀ i, i ≠ d → i ∉ w → insert i w ∈ D ∪ B) :
    5 ≤ D.card := by
  have singles (i) (hi : i ≠ d) : ({i}:Word) ∈ D ∪ B :=
    h _ ho i hi (notMem_empty _)
  obtain ⟨i,hi,h₁⟩ : ∃ i, i ≠ d ∧ ({i}:Word) ∈ D := by
    by_contra! hn
    have ht : ((univ.erase d).image (fun i => ({i}:Word))) ⊆ B := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      have h := (mem_erase.mp hi).1
      exact (mem_union.mp (singles i h)).resolve_left (hn i h)
    have hm := card_le_card ht
    rw [card_image_of_injective _ (show Injective (fun i : Fin 4 => ({i}:Word))
      from fun i j h => singleton_injective h),card_erase_of_mem (mem_univ _)] at hm
    simp at hm
    omega
  obtain ⟨j,l,hji,hj,hli,hl,hjl,_⟩ := last_two hi
  have pair (k) (hk : k ≠ d) (hk' : k ≠ i) : ({i,k}:Word) ∈ D ∪ B := by
    rw [pair_comm]
    exact h _ h₁ k hk (by simp [hk'])
  have h₂ := pair j hj hji
  have h₃ := pair l hl hli
  have hs : spoke i j l ⊆ D ∪ B :=
    insert_subset (mem_union_left _ ho) (insert_subset (mem_union_left _ h₁)
      (insert_subset (singles j hj) (insert_subset (singles l hl)
        (insert_subset h₂ (singleton_subset_iff.mpr h₃)))))
  have ht : ({j,l}:Word) ∈ D ∪ B ∨ ({i,j,l}:Word) ∈ D ∪ B := by
    by_cases hj' : ({j}:Word) ∈ D
    · left;rw [pair_comm];exact h _ hj' l hl (by simp [hjl.symm])
    right
    by_cases hp : ({i,j}:Word) ∈ D
    · rw [show ({i,j,l}:Word) = insert l {i,j} by ext;simp;tauto]
      exact h _ hp l hl (by simp [hli,hjl.symm])
    have h₄ : ({i,l}:Word) ∈ D := by
      by_contra hq
      have e := two_holes hb ((mem_union.mp (singles j hj)).resolve_left hj')
        ((mem_union.mp h₂).resolve_left hp) ((mem_union.mp h₃).resolve_left hq)
        (by intro e;have := congrArg card e;simp [hji.symm] at this)
        (by intro e;have := congrArg card e;simp [hli.symm] at this)
      have hv : j ∈ ({i,l}:Word) := by rw [← e];simp
      simp [hji,hjl] at hv
    rw [show ({i,j,l}:Word) = insert j {i,l} by ext;simp;tauto]
    exact h _ h₄ j hj (by simp [hji,hjl])
  have h₄ : 7 ≤ (D ∪ B).card := by
    have u := seven_words i j l hji.symm hli.symm hjl
    rcases ht with ht|ht
    · exact u.1.ge.trans (card_le_card (insert_subset ht hs))
    exact u.2.ge.trans (card_le_card (insert_subset ht hs))
  have := card_union_le D B
  omega

/-! ## An available side is necessary at a point with three open directions -/

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem grow (hx : a.row a.J X) (hk : k ∈ X)
    (hi : i ∈ P ∩ X) (ht : rel M o i = w)
    (ho : a.openSide P k (region P M o d)) (hd : d ∉ w)
    (hj : j ∈ P) (hj' : rel M o j = insert d w) : j ∈ P ∩ X := by
  refine mem_inter.mpr ⟨hj,b.propagate (mem_inter.mp hi).1 hj hx (mem_inter.mp hi).2 hk
    (adjacent (o:=o) (d:=d) ?_) ?_⟩
  · rw [ht,hj',turn,if_neg hd]
  rw [same_bit (show d ∉ rel M o i by rw [ht];exact hd)]
  exact ho

theorem three_open (hi : i ∈ P) (hx : a.row a.J X) (hk : k ∈ X) (hi' : i ∈ X)
    (ho : ∀ e, e ≠ d → a.openSide P k (region P M (word M i) e)) :
    5 ≤ (P ∩ X).card := by
  let o := word M i
  let D := (P ∩ X).image (rel M o)
  have h : (∅:Word) ∈ D :=
    mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,hi'⟩,by ext;simp [rel,o]⟩
  refine (five_present (b.gap o) h (d:=d) ?_).trans card_image_le
  intro w hw e hn he
  by_cases hz : insert e w ∈ lost P M o
  · exact mem_union_right _ hz
  obtain ⟨j,hj,hj'⟩ := not_lost hz
  obtain ⟨l,hl,hl'⟩ := mem_image.mp hw
  exact mem_union_left _ (mem_image.mpr
    ⟨j,b.grow hx hk hl hl' (ho e hn) he hj hj',hj'⟩)

theorem forced (hi : i ∈ P)
    (ho : ∀ e, e ≠ d → a.openSide P k (region P M (word M i) e)) :
    a.available P Q k (region P M (word M i) d) := by
  obtain ⟨X,hx,hd,hk,hi',ht⟩ := b.witness hi
  have hs := a.mem_sides.mpr ⟨ht,b.three_open hi hx hk hi' ho⟩
  obtain ⟨e,he⟩ := b.through_side hs (mem_inter.mpr ⟨hi,hi'⟩)
  by_cases h : e = d
  · exact ⟨X,hx,by rw [he,h],hk,hd⟩
  exact ((ho e h).2 ⟨X,hx,he,hk⟩).elim

theorem open_origin (o : Word)
    (ho : ∀ d, a.openSide P k (region P M o d)) : False := by
  have h (d) (hd : ({d}:Word) ∉ lost P M o) :
      a.available P Q k (region P M (anti o) d) := by
    obtain ⟨i,hi,hi'⟩ := not_lost hd
    have h₁ : ∀ e, e ≠ d → a.openSide P k (region P M (word M i) e) := by
      intro e hn
      rw [same_bit (show e ∉ rel M o i by simp [hi',hn])]
      exact ho e
    have h₂ := b.forced hi h₁
    rw [changed_bit (show d ∈ rel M o i by simp [hi'])] at h₂
    exact h₂
  let D := univ.filter fun d : Fin 4 => ({d}:Word) ∉ lost P M o
  have ht : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro d hd e he
    by_contra hn
    exact b.different hn _ _ (b.one_available (b.region_mem _ _) (b.region_mem _ _)
      (h _ (mem_filter.mp hd).2) (h _ (mem_filter.mp he).2))
  have hb : (univ \ D).image (fun d => ({d}:Word)) ⊆ lost P M o := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
    by_contra h
    exact (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨mem_univ d,h⟩)
  have ht' := (card_le_card hb).trans (b.gap o)
  rw [card_image_of_injective _ singleton_injective,card_sdiff_of_subset (subset_univ _)] at ht'
  simp only [card_univ,Fintype.card_fin] at ht'
  omega

end Outside

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

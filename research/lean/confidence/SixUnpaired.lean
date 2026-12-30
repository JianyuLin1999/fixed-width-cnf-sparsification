import SixSextet
import SixFit

/-!
# Missing pairs of four-traces on six points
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

structure Sextet (H : Finset I) : Prop where
  sub : H ⊆ a.J
  size : H.card = 6
  price : a.z H < 7/2

namespace Sextet
variable {a : Six V I} (b : a.Sextet H)
include b

theorem short (hr : a.row H R) : R.card ≤ 4 :=
  a.fam.four_below_three (by change a.z R < _; linarith only [a.drop hr,b.price])

theorem pair (hf : F ∈ a.fours H) : (H \ F).card = 2 := by
  obtain ⟨hr,he⟩ := a.mem_fours.mp hf
  rw [card_sdiff_of_subset hr.sub.1,b.size,he]

theorem apart (hf : F ∈ a.fours H) (hg : G ∈ a.fours H) (hne : F ≠ G) :
    Disjoint (H \ F) (H \ G) :=
  a.four_remainders b.sub b.price b.size hf hg hne

theorem triple (hf : F ∈ a.fours H) (hr : a.row H R) (he : R.card = 3) :
    ((H \ F) ∩ R).card ≤ 1 := by
  have h := a.triple_opposite b.sub b.price b.size hr he
  have hc : (H \ R).card = 3 := by rw [card_sdiff_of_subset hr.sub.1,b.size,he]
  obtain ⟨hh,hf'⟩ := a.mem_fours.mp hf
  have ht := a.meet_two b.sub (by linarith only [b.price]) h hh
    (fun e => by rw [e,hf'] at hc;omega)
  by_contra! hn
  have hs := eq_of_subset_of_card_le (inter_subset_left : (H \ F) ∩ R ⊆ H \ F)
    ((b.pair hf).le.trans hn)
  have hs' := inter_eq_left.mp hs
  have hu : H \ R ⊆ F := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact by_contra fun h => hn (hs' (mem_sdiff.mpr ⟨hi,h⟩))
  rw [inter_eq_left.mpr hu,hc] at ht
  omega

theorem one_hole (hf : F ∈ a.fours H) (hu : ∀ S ∈ a.fours H, S = F)
    (hr : a.row H R) : R.card + ((H \ F) ∩ R).card ≤ 4 := by
  have ht := b.short hr
  have hb := (card_le_card (inter_subset_left : (H \ F) ∩ R ⊆ H \ F)).trans (b.pair hf).le
  by_cases e : R.card = 4
  · have h := hu _ (a.mem_fours.mpr ⟨hr,e⟩)
    subst R
    rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left,card_empty]
    omega
  by_cases e' : R.card = 3
  · have := b.triple hf hr e'
    omega
  omega

theorem two_holes (hf : F ∈ a.fours H) (hg : G ∈ a.fours H) (hne : F ≠ G)
    (hu : ∀ S ∈ a.fours H, S = F ∨ S = G) (hr : a.row H R) :
    ((H \ F) ∩ R).card + ((H \ G) ∩ R).card ≤ 2 := by
  have ht := b.short hr
  by_cases e : R.card = 4
  · have h := hu _ (a.mem_fours.mpr ⟨hr,e⟩)
    rcases h with rfl|rfl
    · rw [disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left,card_empty,zero_add]
      exact (card_le_card inter_subset_left).trans (b.pair hg).le
    rw [disjoint_iff_inter_eq_empty.mp (show Disjoint (H \ R) R from
      disjoint_sdiff_self_left),card_empty,add_zero]
    exact (card_le_card inter_subset_left).trans (b.pair hf).le
  by_cases e' : R.card = 3
  · exact Nat.add_le_add (b.triple hf hr e') (b.triple hg hr e')
  have hd := (b.apart hf hg hne).mono
    (inter_subset_left (s₂:=R)) (inter_subset_left (s₂:=R))
  rw [← card_union_of_disjoint hd]
  exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by omega)

end Sextet

/-! ## A six-trace missing an exterior label has three local fours -/

structure Gap (P H B : Finset I) : Prop where
  host : a.row a.J P
  left : a.row P H
  right : a.row P B
  size : H.card = 6
  other : 5 ≤ B.card
  apart : Disjoint B H
  outside : ¬ P ⊆ H ∪ B

namespace Gap
variable {a : Six V I} (b : a.Gap P H B)
include b

theorem six : a.Sextet H :=
  ⟨b.left.sub.1.trans b.host.sub.1,b.size,by linarith only [a.drop b.left,a.small b.host]⟩

theorem cheap : a.x P B < 3/2 := by
  linarith only [a.small b.host,a.three b.other,a.split b.right.sub.1]

theorem sample {m : ℕ} (hm : 0 < m) (hs : A ⊆ H) (ht : C ⊆ H) (hc : A.card + C.card = 2*m)
    (hu : ∀ S, a.row H S → (A ∩ S).card + (C ∩ S).card ≤ m) : False := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp b.outside
  rw [mem_union,not_or] at hn
  have hz : a.z P < 5 := by linarith only [a.small b.host]
  have t := a.sdiff_alt b.right b.left b.apart.symm
  have h := QuadDozen.bill a.fam b.right (hs.trans t) (ht.trans t)
    (mem_sdiff.mpr ⟨hi,hn.2⟩) (b:=2*m) (c:=m) (by
      intro R hr _
      by_cases he : R = H
      · subst R
        rw [inter_eq_left.mpr hs,inter_eq_left.mpr ht,if_neg hn.1,hc,Nat.add_zero]
      have h : (A ∩ R).card + (C ∩ R).card ≤ m := by
        have e₁ : A ∩ (H ∩ R) = A ∩ R := by rw [← inter_assoc,inter_eq_left.mpr hs]
        have e₂ : C ∩ (H ∩ R) = C ∩ R := by rw [← inter_assoc,inter_eq_left.mpr ht]
        rw [← e₁,← e₂]
        by_cases h : (H ∩ R).Nonempty
        · apply hu
          refine a.trace hr b.left.sub.1 h fun ht => ?_
          have := a.meet_four hz b.left hr (Ne.symm he)
          rw [inter_eq_left.mpr ht,b.size] at this;omega
        rw [not_nonempty_iff_eq_empty.mp h,inter_empty,inter_empty,card_empty]
        omega
      split <;> omega)
  change _ ≤ _ * a.x P B at h
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : (A.card:ℝ) + C.card = 2 * m := by exact_mod_cast hc
  push_cast at h
  linarith only [h,he,mul_lt_mul_of_pos_left b.cheap hm']

theorem three : 3 ≤ (a.fours H).card := by
  by_contra! hn
  have d := b.six
  rcases show (a.fours H).card = 0 ∨ (a.fours H).card = 1 ∨
      (a.fours H).card = 2 by omega with h|h|h
  · apply b.sample (A:=H) (C:=∅) (m:=3) (by decide) Subset.rfl (empty_subset _) (by rw [d.size,card_empty])
    intro S hs
    rw [inter_eq_right.mpr hs.sub.1,empty_inter,card_empty]
    have hl := d.short hs
    by_contra! ht
    have hm := a.mem_fours.mpr ⟨hs,show S.card = 4 by omega⟩
    rw [card_eq_zero.mp h] at hm
    exact notMem_empty _ hm
  · obtain ⟨F,hf⟩ := card_eq_one.mp h
    have hh : F ∈ a.fours H := by simp [hf]
    apply b.sample (A:=H) (C:=H \ F) (m:=4) (by decide) Subset.rfl sdiff_subset
      (by rw [d.size,d.pair hh])
    intro S hs
    rw [inter_eq_right.mpr hs.sub.1]
    exact d.one_hole hh (by simp [hf]) hs
  obtain ⟨F,G,hne,e⟩ := card_eq_two.mp h
  have hf : F ∈ a.fours H := by simp [e]
  have hg : G ∈ a.fours H := by simp [e]
  apply b.sample (A:=H \ F) (C:=H \ G) (m:=2) (by decide) sdiff_subset sdiff_subset
    (by rw [d.pair hf,d.pair hg])
  intro S hs
  exact d.two_holes hf hg hne (by simp [e]) hs

end Gap

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

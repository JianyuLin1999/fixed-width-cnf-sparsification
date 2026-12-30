import SixtyFivePair

/-!
# A separating family of four-sets on seven points
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- Hypotheses for a family of four-sets in which no point has constant
membership. Other members separate the two points supplied by split. -/
structure SevenPattern (J : Finset I) (F : Finset I → Prop) : Prop where
  size : J.card = 7
  sub : ∀ {A}, F A → A ⊆ J
  four : ∀ {A}, F A → A.card = 4
  meet : ∀ {A B}, F A → F B → A ≠ B → (A ∩ B).card ≤ 2
  split : ∀ {A i}, F A → i ∈ A → ∃ j ∈ A, ∀ B, F B → A ≠ B → (i ∈ B ↔ j ∉ B)
  yes : ∀ i ∈ J, ∃ A, F A ∧ i ∈ A
  no : ∀ i ∈ J, ∃ A, F A ∧ i ∉ A

namespace SevenPattern
variable {F : Finset I → Prop} (s : SevenPattern J F)
include s

theorem two (ha : F A) (hb : F B) (he : A ≠ B) : (A ∩ B).card = 2 := by
  refine (s.meet ha hb he).antisymm ?_
  by_contra! h
  have hv : (A ∩ B).Nonempty := by
    apply card_pos.mp
    have := card_le_card (union_subset (s.sub ha) (s.sub hb))
    have he' := card_union_add_card_inter A B
    rw [s.four ha,s.four hb] at he'
    have := s.size
    omega
  obtain ⟨p,hp⟩ := hv
  obtain ⟨hp',_⟩ := mem_inter.mp hp
  obtain ⟨C,hc,hcp⟩ := s.no p (s.sub ha hp')
  have hne : A ≠ C := fun e => hcp (e ▸ hp')
  have hi : A.erase p ⊆ A ∩ C := by
    intro i hii
    obtain ⟨hne',hi⟩ := mem_erase.mp hii
    obtain ⟨j,hj,hs⟩ := s.split ha hi
    have hn : i ∉ B := fun hi' =>
      hne' (card_le_one.mp (by omega) i (mem_inter.mpr ⟨hi,hi'⟩) p hp)
    have hj' : j ∈ B := by by_contra hh;exact hn ((hs B hb he).mpr hh)
    have eq := card_le_one.mp (show (A ∩ B).card ≤ 1 by omega) j
      (mem_inter.mpr ⟨hj,hj'⟩) p hp
    exact mem_inter.mpr ⟨hi,(hs C hc hne).mpr (eq.symm ▸ hcp)⟩
  have := (card_le_card hi).trans (s.meet ha hc hne)
  rw [card_erase_of_mem hp',s.four ha] at this
  omega

theorem outside (ha : F A) (hb : F B) (he : A ≠ B) :
    ∃ p ∈ J, p ∉ A ∪ B := by
  apply not_subset.mp
  intro ht
  have := card_le_card ht
  have hu := card_union_add_card_inter A B
  rw [s.four ha,s.four hb,s.two ha hb he] at hu
  have := s.size
  omega

theorem triple (ha : F A) (hb : F B) (hc : F C)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    (A ∩ B ∩ C).Nonempty ∧ J ⊆ A ∪ B ∪ C := by
  obtain ⟨p,hp,hn⟩ := s.outside ha hb hab
  have hu := card_union_add_card_inter A B
  rw [s.four ha,s.four hb,s.two ha hb hab] at hu
  have hv := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [s.two ha hc hac,s.two hb hc hbc,← union_inter_distrib_right] at hv
  have eq : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext i; simp only [mem_inter];tauto
  rw [eq] at hv
  have hw := card_union_add_card_inter (A ∪ B) C
  rw [s.four hc] at hw
  have hn' : 0 < (A ∩ B ∩ C).card := by
    by_contra! ht
    have eq : A ∪ B = A ∪ B ∪ C :=
      eq_of_subset_of_card_le subset_union_left (by omega)
    have hp' : p ∉ C := fun h => hn (eq.symm ▸ mem_union_right (A ∪ B) h)
    obtain ⟨D,hd,hpd⟩ := s.yes p hp
    obtain ⟨j,hj,hs⟩ := s.split hd hpd
    have aux (R) (hr : F R) (ht : p ∉ R) : j ∈ R := by
      by_contra he
      exact ht ((hs R hr (fun e => ht (e ▸ hpd))).mpr he)
    exact (Nat.not_lt.mpr ht) (card_pos.mpr ⟨j,mem_inter.mpr ⟨mem_inter.mpr
      ⟨aux A ha (fun h => hn (mem_union_left _ h)),
        aux B hb (fun h => hn (mem_union_right _ h))⟩,aux C hc hp'⟩⟩)
  refine ⟨card_pos.mp hn',?_⟩
  have hsub := union_subset (union_subset (s.sub ha) (s.sub hb)) (s.sub hc)
  have h := s.size
  exact (eq_of_subset_of_card_le hsub (by omega)).symm.subset

theorem impossible : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by rw [s.size];decide)
  obtain ⟨A,ha,hxa⟩ := s.yes x hx
  obtain ⟨B,hb,hxb⟩ := s.no x hx
  have hab : A ≠ B := fun h => hxb (h ▸ hxa)
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (s.two ha hb hab)
  have hi := mem_inter.mp (show i ∈ A ∩ B by rw [he];simp)
  have hj := mem_inter.mp (show j ∈ A ∩ B by rw [he];simp)
  obtain ⟨C,hc,hci⟩ := s.no i (s.sub ha hi.1)
  obtain ⟨D,hd,hdj⟩ := s.no j (s.sub ha hj.1)
  have hac : A ≠ C := fun h => hci (h ▸ hi.1)
  have hbc : B ≠ C := fun h => hci (h ▸ hi.2)
  have had : A ≠ D := fun h => hdj (h ▸ hj.1)
  have hbd : B ≠ D := fun h => hdj (h ▸ hj.2)
  have hr (l) (hl : l ∈ A ∩ B) (hl' : l ∈ C ∩ D) : False := by
    rw [he,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hci (mem_inter.mp hl').1
    · exact hdj (mem_inter.mp hl').2
  obtain ⟨⟨l,hl⟩,hC⟩ := s.triple ha hb hc hab hac hbc
  have hcd : C ≠ D := fun h => hr l (mem_inter.mp hl).1
    (mem_inter.mpr ⟨(mem_inter.mp hl).2,h ▸ (mem_inter.mp hl).2⟩)
  obtain ⟨p,hp,hn⟩ := s.outside ha hb hab
  have hp' : p ∈ C ∩ D := mem_inter.mpr
    ⟨(mem_union.mp (hC hp)).resolve_left hn,
      (mem_union.mp ((s.triple ha hb hd hab had hbd).2 hp)).resolve_left hn⟩
  obtain ⟨u,hu⟩ := (s.triple hc hd ha hcd hac.symm had.symm).1
  obtain ⟨v,hv⟩ := (s.triple hc hd hb hcd hbc.symm hbd.symm).1
  obtain ⟨hu',hua⟩ := mem_inter.mp hu
  obtain ⟨hv',hvb⟩ := mem_inter.mp hv
  have he' : u = v := card_le_one.mp (show ((C ∩ D).erase p).card ≤ 1 by
    rw [card_erase_of_mem hp',s.two hc hd hcd]) u
      (mem_erase.mpr ⟨fun h => hn (mem_union_left _ (h ▸ hua)),hu'⟩) v
      (mem_erase.mpr ⟨fun h => hn (mem_union_right _ (h ▸ hvb)),hv'⟩)
  exact hr u (mem_inter.mpr ⟨hua,he'.symm ▸ hvb⟩) hu'

end SevenPattern

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

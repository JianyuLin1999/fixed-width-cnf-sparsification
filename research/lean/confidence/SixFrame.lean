import SixPartners
import SixNoFlat

/-!
# Large sides in a maximal row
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

def sides (P : Finset I) := (a.rows P).filter fun H => 5 ≤ H.card
def faces (H : Finset I) := (a.rows H).filter fun S => 3 ≤ S.card

@[simp] theorem mem_sides : H ∈ a.sides P ↔ a.row P H ∧ 5 ≤ H.card := by simp [sides]
@[simp] theorem mem_faces : S ∈ a.faces H ↔ a.row H S ∧ 3 ≤ S.card := by simp [faces]

structure Wide (P : Finset I) : Prop where
  host : a.row a.J P
  size : 13 ≤ P.card
  max : a.bounded P.card

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem ground : P ⊆ a.J := b.host.sub.1
theorem top : P.card ≤ 15 := a.fifteen b.host
theorem price : a.z P < 9/2 := a.small b.host
theorem five : a.z P < 5 := by linarith only [b.price]

theorem opp (hh : H ∈ a.sides P) : P \ H ∈ a.sides P := by
  obtain ⟨hr,he⟩ := a.mem_sides.mp hh
  refine a.mem_sides.mpr ⟨a.partners b.host b.size hr he,?_⟩
  rw [card_sdiff_of_subset hr.sub.1]
  have := a.second b.host hr
  have := b.size
  omega

theorem tall (hh : H ∈ a.sides P) : 7 ≤ H.card ∨ 7 ≤ (P \ H).card := by
  rw [card_sdiff_of_subset (a.mem_sides.mp hh).1.sub.1]
  have := b.size
  omega

theorem large : ∃ H ∈ a.sides P, 7 ≤ H.card := by
  obtain ⟨H,hr,he⟩ := a.five_trace b.host ((by decide : 12 ≤ 13).trans b.size) b.max
  have hh := a.mem_sides.mpr ⟨hr,he⟩
  rcases b.tall hh with h|h
  · exact ⟨H,hh,h⟩
  exact ⟨_,b.opp hh,h⟩

theorem half (hh : H ∈ a.sides P) (he : 7 ≤ H.card) :
    1/2 < a.u P H := by
  obtain ⟨hb,hn⟩ := a.mem_sides.mp (b.opp hh)
  have h := a.large_side b.ground b.price (a.mem_sides.mp hh).1 he
  linarith only [h.1 _ hb disjoint_sdiff_self_left,a.large_cheap b.host hb hn]

theorem local_side (hh : H ∈ a.sides P) (he : 7 ≤ H.card)
    (hs : S ∈ a.sides P) (hne : S ≠ H) (ho : S ≠ P \ H) :
    H ∩ S ∈ a.faces H := by
  obtain ⟨hr,h₅⟩ := a.mem_sides.mp hh
  obtain ⟨ht,_⟩ := a.mem_sides.mp hs
  have hi := a.meet_four b.five hr ht hne.symm
  have hl : 3 ≤ (H ∩ S).card := by
    have hn : P \ S ≠ H := fun e => ho (by
      rw [← e,Finset.sdiff_sdiff_eq_self ht.sub.1])
    have h := a.meet_four b.five hr (a.mem_sides.mp (b.opp hs)).1 hn.symm
    rw [cut_other hr.sub.1,card_sdiff_of_subset inter_subset_left] at h
    omega
  refine a.mem_faces.mpr ⟨a.trace ht hr.sub.1 (card_pos.mp (by omega)) ?_,hl⟩
  intro hu
  rw [inter_eq_left.mpr hu] at hi
  omega

end Wide

/-! ## Local coordinate sides and their weights -/

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem face_pair (hh : H ∈ a.sides P) (he : 7 ≤ H.card) (hf : F ∈ a.faces H) :
    H \ F ∈ a.faces H ∧ 1/2 < a.u H F ∧ (F.card = 4 ∨ (H \ F).card = 4) := by
  obtain ⟨hr,_⟩ := a.mem_sides.mp hh
  obtain ⟨hs,h₃⟩ := a.mem_faces.mp hf
  have hu := a.second b.host hr
  have hz := a.below_seven b.host hr
  have ht := a.fam.four_below_three (show a.z F < 3 by linarith only [a.drop hs,hz])
  have hH := hr.sub.1.trans b.ground
  have h : 3 ≤ (H \ F).card := by rw [card_sdiff_of_subset hs.sub.1];omega
  by_cases h₄ : F.card = 4
  · have d := (a.local_sample b.host hr he hs h₄).1
    exact ⟨a.mem_faces.mpr ⟨d,h⟩,a.local_four_heavy hH hz hs h₄ d he,Or.inl h₄⟩
  have e : F.card = 3 := by omega
  have hn : H.card = 7 := by
    by_contra h'
    have d := a.oct hH (by omega) hz
    exact d.no_three hs e
  have d := a.seven hH hn hz
  have hb := d.three_four hs e
  exact ⟨a.mem_faces.mpr ⟨hb,h⟩,a.local_three_heavy d hH hs e hb,Or.inr
    (by rw [card_sdiff_of_subset hs.sub.1,hn,e])⟩

theorem supports (hh : H ∈ a.sides P) (he : 7 ≤ H.card)
    (hf : F ∈ a.faces H) (hg : G ∈ a.faces H) (hne : F ≠ G)
    (hs : U ⊆ P) (hn : U.card ≤ 8) (hh' : H ⊆ U)
    (hF : ∀ R, a.row P R → H ∩ R = F → R ⊆ U)
    (hG : ∀ R, a.row P R → H ∩ R = G → R ⊆ U) : False := by
  have h₁ := (a.mem_faces.mp hf).1
  have h₂ := (a.mem_faces.mp hg).1
  have ht := (a.mem_sides.mp hh).1
  have h : a.u P H + a.u H F + a.u H G ≤ a.amt P (fun R => R ⊆ U) := by
    rw [a.trace_u ht.sub.1 h₁,a.trace_u ht.sub.1 h₂,u,amt,amt,amt,amt,a.plus,a.plus]
    refine a.less fun R hr => ?_
    by_cases t : R = H
    · subst R; simp [hh',(ne_of_ssubset h₁.sub).symm,(ne_of_ssubset h₂.sub).symm]
    by_cases e : H ∩ R = F
    · simp [e,hne,t,hF R hr e]
    by_cases e' : H ∩ R = G
    · rw [no t,no e,yes e',yes (hG R hr e')]; norm_num
    simp [t,e,e',mark_nn]
  have hl : 5 ≤ (P \ U).card := by
    rw [card_sdiff_of_subset hs]
    have := b.size
    omega
  linarith only [a.support_cost hs,h,b.half hh he,(b.face_pair hh he hf).2.1,
    (b.face_pair hh he hg).2.1,b.price,a.three hl]

end Wide

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

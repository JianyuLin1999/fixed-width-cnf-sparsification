import SixSurject

/-!
# Local geometry of all seven- and eight-sides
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

theorem within_eight (hs : H ⊆ a.J) (he : H.card = 8) (hz : a.z H < 7/2) : a.Within H := by
  obtain ⟨D,d,c,_⟩ := a.cube hs he hz
  have b := a.oct hs he hz
  have hd : a.faces H = D := by
    ext F
    rw [a.mem_faces]
    refine ⟨fun h => d.four b h.1 ?_,fun h => ⟨(d.half F h).1,(d.half F h).2 ▸ by decide⟩⟩
    have := b.no_three h.1
    have := b.small _ h.1
    omega
  refine ⟨hd ▸ d.size,hd ▸ c.sep,?_⟩
  intro R hr hm
  have h : 2 ≤ (octMiss D R).card := d.two_missing b c hr hm
  obtain ⟨F,hf,G,hg,hn⟩ := one_lt_card.mp h
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  rw [hd]
  refine ⟨_,d.opp F hf,_,d.opp G hg,?_,fun i hi => mem_sdiff.mpr
    ⟨hr.sub.1 hi,disjoint_right.mp hf' hi⟩,
    fun i hi => mem_sdiff.mpr ⟨hr.sub.1 hi,disjoint_right.mp hg' hi⟩⟩
  intro e
  have h := congrArg (fun X => H \ X) e
  rw [Finset.sdiff_sdiff_eq_self (d.half F hf).1.sub.1,
    Finset.sdiff_sdiff_eq_self (d.half G hg).1.sub.1] at h
  exact hn h

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem within (hh : H ∈ a.sides P) (he : 7 ≤ H.card) : a.Within H := by
  have h := (a.mem_sides.mp hh).1
  have hz := a.below_seven b.host h
  have := a.second b.host h
  rcases show H.card = 7 ∨ H.card = 8 by omega with e|e
  · exact a.within_seven (a.seven (h.sub.1.trans b.ground) e hz)
  exact a.within_eight (h.sub.1.trans b.ground) e hz

end Wide

/-! ## The six sides transverse to a large side -/

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem side_inj (hh : H ∈ a.sides P) (hs : S ∈ a.sides P) (ht : R ∈ a.sides P)
    (hf : H ∩ S ∈ a.faces H) (e : H ∩ S = H ∩ R) : S = R := by
  have h := (a.mem_sides.mp hh).1
  obtain ⟨hf,hc⟩ := a.mem_faces.mp hf
  obtain ⟨hs,h₅⟩ := a.mem_sides.mp hs
  obtain ⟨ht,h₅'⟩ := a.mem_sides.mp ht
  have hl := a.fam.four_below_three (show a.z (H ∩ S) < 3 by
    linarith only [a.below_seven b.host h,a.drop hf])
  apply a.local_uniq b.host h hf hc hs ht rfl e.symm
  · intro h'
    rw [inter_eq_right.mpr h'] at hl
    omega
  intro h'
  rw [e,inter_eq_right.mpr h'] at hl
  omega

theorem sides_count (hh : H ∈ a.sides P) (he : 7 ≤ H.card)
    (hd : a.Within H) : (a.sides P).card = 8 := by
  have h := (a.mem_sides.mp hh).1
  have hn : P \ H ≠ H := by
    obtain ⟨i,hi⟩ := h.ne
    intro e
    have h' : i ∈ P \ H := by rw [e]; exact hi
    exact (mem_sdiff.mp h').2 hi
  let D := ((a.sides P).erase H).erase (P \ H)
  have hD (S) (hs : S ∈ D) : S ∈ a.sides P ∧ H ∩ S ∈ a.faces H := by
    obtain ⟨ho,h⟩ := mem_erase.mp hs
    obtain ⟨hn,hs⟩ := mem_erase.mp h
    exact ⟨hs,b.local_side hh he hs hn ho⟩
  have hin : Set.InjOn (fun S => H ∩ S) (D : Set (Finset I)) :=
    fun _ hs _ ht e => b.side_inj hh (hD _ hs).1 (hD _ ht).1 (hD _ hs).2 e
  have hu : D.image (fun S => H ∩ S) = a.faces H := by
    refine Subset.antisymm (image_subset_iff.mpr fun S hs => (hD S hs).2) ?_
    intro F hf
    obtain ⟨S,hs,he'⟩ := b.induce hh he hf
    have hr := (a.mem_faces.mp hf).1
    refine mem_image.mpr ⟨S,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hs⟩⟩,he'⟩
    · intro e
      rw [e,disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right] at he'
      exact hr.ne.ne_empty he'.symm
    intro e
    rw [e,inter_self] at he'
    exact hr.sub.2 he'.le
  have ht := congrArg card hu
  rw [card_image_of_injOn hin,hd.size] at ht
  unfold D at ht
  rw [card_erase_of_mem (mem_erase.mpr ⟨hn,b.opp hh⟩),card_erase_of_mem hh] at ht
  omega

end Wide

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

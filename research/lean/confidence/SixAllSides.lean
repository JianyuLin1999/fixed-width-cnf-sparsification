import SixNear

/-!
# A four-point half measure on every six-side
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

open Axes
namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem section_three (hh : H ∈ a.sides P) (he : H.card = 6) (ha : A ∈ a.sides P)
    (ht : A.card = 7) (hb : (P \ A).card = 7) :
    a.row A (A ∩ H) ∧ (A ∩ H).card = 3 := by
  have t (B) (h : B ∈ a.sides P) (h₁ : B.card = 7) : 3 ≤ (B ∩ H).card :=
    (a.mem_faces.mp (c.wide.local_side h h₁.ge hh (fun e => by rw [e,h₁] at he;omega)
      (fun e => by
        rw [e,card_sdiff_of_subset (a.mem_sides.mp h).1.sub.1,h₁] at he
        have := c.low
        omega))).2
  have h₁ := t _ ha ht
  have h₂ := t _ (c.wide.opp ha) hb
  rw [inter_comm,cut_other (a.mem_sides.mp hh).1.sub.1,
    card_sdiff_of_subset inter_subset_left,inter_comm H A] at h₂
  have h : (A ∩ H).card = 3 := by omega
  exact ⟨a.trace (a.mem_sides.mp hh).1 (a.mem_sides.mp ha).1.sub.1
    (card_pos.mp (by omega)) (fun e => by rw [inter_eq_left.mpr e] at h;omega),h⟩

theorem two_points (hh : H ∈ a.sides P) (he : H.card = 6) (ha : A ∈ a.sides P)
    (ht : A.card = 7) (hb : (P \ A).card = 7) :
    ∃ D ⊆ A ∩ H, D.card = 2 ∧
      ∀ R, a.row P R → R ⊆ H → R ≠ H → 1 < (D ∩ R).card → R ⊆ A := by
  obtain ⟨hc,h₃⟩ := c.section_three hh he ha ht hb
  have h := (a.mem_sides.mp ha).1
  have d := a.seven (h.sub.1.trans c.wide.ground) ht (a.below_seven c.wide.host h)
  obtain ⟨D,hd,m,hm,he',hs⟩ := a.sample_triple d hc h₃
  have := card_le_card hd
  have h₁ : m = 1 := by omega
  subst m
  refine ⟨D,hd,he',fun R hr hR hn ht' => ?_⟩
  by_contra hx
  have hr' : a.row A (A ∩ R) := by
    apply a.trace hr h.sub.1
    · exact (card_pos.mp (show 0 < (D ∩ R).card by omega)).mono (inter_subset_inter (hd.trans inter_subset_left) Subset.rfl)
    intro t
    have := card_le_card (t.trans hR);omega
  have hs' : A ∩ R = A ∩ H := by
    have h' := inter_subset_inter (Subset.rfl : A ⊆ A) hR
    refine Subset.antisymm h' (hs _ hr' h' ?_)
    rw [← inter_assoc,inter_eq_left.mpr (hd.trans inter_subset_left)]
    exact ht'
  have hn' : ¬H ⊆ A := fun h => by rw [inter_eq_right.mpr h] at h₃;omega
  exact hn (a.local_uniq c.wide.host h hc h₃.ge hr (a.mem_sides.mp hh).1 hs' rfl hx hn')

theorem six_sample (hh : H ∈ a.sides P) (he : H.card = 6) : a.sampled P H := by
  obtain ⟨A,ha,ht,hb⟩ := c.balanced (c.other_card hh he).1
  obtain ⟨D,hd,hd',hdR⟩ := c.two_points hh he ha ht hb
  obtain ⟨E,hu,hu',huR⟩ := c.two_points hh he (c.wide.opp ha) hb
    (by rw [Finset.sdiff_sdiff_eq_self (a.mem_sides.mp ha).1.sub.1,ht])
  have hdA := hd.trans inter_subset_left
  have heA := hu.trans inter_subset_left
  have h₀ := disjoint_sdiff_self_right.mono hdA heA
  refine ⟨D ∪ E,union_subset (hd.trans inter_subset_right) (hu.trans inter_subset_right),
    2,by decide,by rw [card_union_of_disjoint h₀,hd',hu'],?_⟩
  intro R hr hs h
  by_contra hn
  have hne : R ≠ H := fun e => hn e.ge
  have h₁ : (D ∩ R).card ≤ 2 := (card_le_card inter_subset_left).trans hd'.le
  have h₂ : (E ∩ R).card ≤ 2 := (card_le_card inter_subset_left).trans hu'.le
  rw [union_inter_distrib_right] at h
  have h₃ := lt_of_lt_of_le h (card_union_le (D ∩ R) (E ∩ R))
  by_cases hl : 1 < (D ∩ R).card
  · have e := disjoint_sdiff_self_left.mono heA (hdR R hr hs hne hl)
    rw [disjoint_iff_inter_eq_empty.mp e,card_empty] at h₃
    omega
  have e := disjoint_sdiff_self_right.mono hdA (huR R hr hs hne (by omega))
  rw [disjoint_iff_inter_eq_empty.mp e,card_empty] at h₃
  omega

end Near

/-! ## A half measure and a strict weight bound on every side -/

open Seven

theorem seven_sample (b : Seven a.W a.w a.f a.T H) :
    ∃ D ⊆ H, D.card = 4 ∧ ∀ R, a.row H R → (D ∩ R).card ≤ 2 := by
  obtain ⟨g,c⟩ := b.model a.opt
  let S : Finset (Fin 7) := {0,3,5,6}
  refine ⟨S.image g,by rw [← c.image];exact image_mono g (subset_univ _),by
    rw [card_image_of_injective _ c.inj];decide,?_⟩
  intro R hr
  by_cases he : R.card ≤ 2
  · exact (card_le_card inter_subset_right).trans he
  obtain ⟨i,rfl⟩ := c.cover _ hr (by omega)
  rw [← image_inter _ _ c.inj,card_image_of_injective _ c.inj]
  exact (show ∀ i, (S ∩ side i).card ≤ 2 by decide) i

open Axes
namespace Near
variable {a : Six V I} {M : Fin 4 → Finset I} (c : a.Near P M)
variable {d e f g : Fin 4} {x y o w : Word}
include c

theorem sample (hh : H ∈ a.sides P) : a.sampled P H := by
  have hr := (a.mem_sides.mp hh).1
  have hl := c.six hh
  have hu := a.second c.wide.host hr
  have hs := hr.sub.1.trans c.wide.ground
  have hz := a.below_seven c.wide.host hr
  rcases show H.card = 6 ∨ H.card = 7 ∨ H.card = 8 by omega with h|h|h
  · exact c.six_sample hh h
  · obtain ⟨D,hd,he,hb⟩ := a.seven_sample (a.seven hs h hz)
    refine ⟨D,hd,2,by decide,he,fun R ht hsub hn => ?_⟩
    by_contra ne
    exact hn.not_ge (hb R (a.inside ht hr.sub.1 ⟨hsub,ne⟩))
  refine ⟨H,Subset.rfl,4,by decide,h,fun R ht _ hn => ?_⟩
  by_contra ne
  exact hn.not_ge (a.meet_four c.wide.five hr ht (fun e => ne e.le))

theorem heavy (hh : H ∈ a.sides P) : 1/2 < a.u P H := by
  obtain ⟨hb,hn⟩ := a.mem_sides.mp (c.wide.opp hh)
  have h := a.sampled_half (a.mem_sides.mp hh).1 (c.sample hh) hb
  linarith only [h,a.large_cheap c.wide.host hb hn]

end Near

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

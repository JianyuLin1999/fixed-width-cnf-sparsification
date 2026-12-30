import SixFrame

/-!
# Every local coordinate is induced by a global pair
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

namespace Wide
variable {a : Six V I} (b : a.Wide P)
include b

theorem lift_four (hh : H ∈ a.sides P) (he : 7 ≤ H.card) (hf : F ∈ a.faces H)
    (h₄ : F.card = 4) : ∃ R ∈ a.sides P, H ∩ R = F := by
  obtain ⟨hr,_⟩ := a.mem_sides.mp hh
  have hs := (a.mem_faces.mp hf).1
  let G := H \ F
  have hg : G ∈ a.faces H := (b.face_pair hh he hf).1
  obtain ⟨ht,h₃⟩ := a.mem_faces.mp hg
  have hne : F ≠ G := by
    obtain ⟨i,hi⟩ := hs.ne
    exact fun e => (mem_sdiff.mp (e ▸ hi : i ∈ G)).2 hi
  by_contra! hn
  have small (R) (hR : a.row P R) (h : H ∩ R = F ∨ H ∩ R = G) : R.card ≤ 4 := by
    by_contra! h₅
    have hu := a.mem_sides.mpr ⟨hR,h₅⟩
    rcases h with h|h
    · exact hn R hu h
    exact hn _ (b.opp hu) (by rw [cut_other hr.sub.1,h];exact Finset.sdiff_sdiff_eq_self hs.sub.1)
  have fix (R) (hR : a.row P R) (h : H ∩ R = F) : R ⊆ H :=
    inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right
      (by rw [h,h₄];exact small _ hR (Or.inl h)))
  by_cases lift : ∃ X, a.row P X ∧ H ∩ X = G ∧ ¬X ⊆ H
  · obtain ⟨X,hx,hX,hx'⟩ := lift
    have hsize : (H ∪ X).card ≤ 8 := by
      have ht := card_union_add_card_inter H X
      rw [hX,show G = H \ F from rfl,card_sdiff_of_subset hs.sub.1,h₄] at ht
      have := small X hx (Or.inr hX)
      omega
    refine b.supports hh he hf hg hne (union_subset hr.sub.1 hx.sub.1) hsize
      subset_union_left (fun R hR h => (fix R hR h).trans subset_union_left) ?_
    intro R hR h
    by_cases hl : R ⊆ H
    · exact hl.trans subset_union_left
    have e := a.local_uniq b.host hr ht h₃ hR hx h hX hl hx'
    rw [e]; exact subset_union_right
  refine b.supports hh he hf hg hne hr.sub.1 (a.second b.host hr) Subset.rfl fix ?_
  intro R hR h
  by_contra h'
  exact lift ⟨R,hR,h,h'⟩

theorem induce (hh : H ∈ a.sides P) (he : 7 ≤ H.card) (hf : F ∈ a.faces H) :
    ∃ R ∈ a.sides P, H ∩ R = F := by
  obtain ⟨hg,_,h₄⟩ := b.face_pair hh he hf
  rcases h₄ with h|h
  · exact b.lift_four hh he hf h
  obtain ⟨R,hr,hR⟩ := b.lift_four hh he hg h
  exact ⟨_,b.opp hr,by rw [cut_other (a.mem_sides.mp hh).1.sub.1,hR,
    Finset.sdiff_sdiff_eq_self (a.mem_faces.mp hf).1.sub.1]⟩

end Wide

/-! ## Separation and two fixed directions in a punctured three-cube -/

structure Within (H : Finset I) : Prop where
  size : (a.faces H).card = 6
  sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∃ F ∈ a.faces H, i ∈ F ∧ j ∉ F
  small : ∀ R, a.row H R → R.card ≤ 2 →
    ∃ F ∈ a.faces H, ∃ G ∈ a.faces H, F ≠ G ∧ R ⊆ F ∧ R ⊆ G

open Seven

set_option maxHeartbeats 3000000 in
theorem within_seven (b : Seven a.W a.w a.f a.T H) : a.Within H := by
  obtain ⟨g,d⟩ := b.model a.opt
  let s := fun i : Fin 6 => (side i).image g
  have hs (i) : s i ∈ a.faces H := a.mem_faces.mpr ⟨d.rows i,by
    unfold s; rw [card_image_of_injective _ d.inj];exact (side_size i).1⟩
  have hin : Injective s := by
    have ht : ∀ i j, side i = side j → i = j := by decide
    exact fun i j h => ht i j (image_injective d.inj h)
  have pull (i) (hi : i ∈ H) : ∃ p, g p = i := by
    rw [← d.image] at hi
    obtain ⟨p,_,e⟩ := mem_image.mp hi
    exact ⟨p,e⟩
  constructor
  · have h : a.faces H = univ.image s := by
      refine Subset.antisymm (fun R hr => ?_) (image_subset_iff.mpr fun i _ => hs i)
      obtain ⟨hr,hc⟩ := a.mem_faces.mp hr
      obtain ⟨i,hi⟩ := d.cover _ hr hc
      exact mem_image.mpr ⟨i,mem_univ i,hi⟩
    rw [h,card_image_of_injective _ hin];simp
  · intro i hi j hj hn
    obtain ⟨p,rfl⟩ := pull i hi
    obtain ⟨q,rfl⟩ := pull j hj
    have ht : ∀ p q, p ≠ q → ∃ i, p ∈ side i ∧ q ∉ side i := by decide
    obtain ⟨l,hl,hl'⟩ := ht p q (fun e => hn (congrArg g e))
    exact ⟨_,hs l,(d.image_mem _ _).mpr hl,fun h => hl' ((d.image_mem _ _).mp h)⟩
  intro R hr hc
  obtain ⟨p,q,h⟩ : ∃ p q, R = {g p,g q} := by
    by_cases he : R.card = 2
    · obtain ⟨i,j,_,e⟩ := card_eq_two.mp he
      obtain ⟨p,hp⟩ := pull i (hr.sub.1 (by simp [e]))
      obtain ⟨q,hq⟩ := pull j (hr.sub.1 (by simp [e]))
      exact ⟨p,q,by rw [hp,hq,e]⟩
    have := card_pos.mpr hr.ne
    obtain ⟨i,e⟩ := card_eq_one.mp (show R.card = 1 by omega)
    obtain ⟨p,hp⟩ := pull i (hr.sub.1 (by simp [e]))
    exact ⟨p,p,by simp [e,hp]⟩
  have tab : ∀ p q, (∃ i j, i ≠ j ∧ p ∈ side i ∧ q ∈ side i ∧
      p ∈ side j ∧ q ∈ side j) ∨ (∃ r, r ≠ p ∧ r ≠ q ∧
        ∀ l, r ∈ side l → p ∈ side l ∨ q ∈ side l) := by decide
  subst R
  rcases tab p q with ⟨i,j,hij,h₁,h₂,h₃,h₄⟩|⟨r,hp,hq,ht⟩
  · exact ⟨_,hs i,_,hs j,hin.ne hij,
      insert_subset ((d.image_mem _ _).mpr h₁)
        (singleton_subset_iff.mpr ((d.image_mem _ _).mpr h₂)),
      insert_subset ((d.image_mem _ _).mpr h₃)
        (singleton_subset_iff.mpr ((d.image_mem _ _).mpr h₄))⟩
  exact (d.no_pair b hr (by simp : g p ∈ _) (by simp : g q ∈ _)
    (show g r ∉ _ by simp [d.inj.ne hp,d.inj.ne hq]) ht).elim

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

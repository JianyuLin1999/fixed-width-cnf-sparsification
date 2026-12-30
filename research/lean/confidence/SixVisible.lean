import SixOutside

/-!
# At most one marked side is available in the disjoint pool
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

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem visible (hh : H ∈ a.sides P)
    (hv : a.available P Q k H ∨ ¬a.extendsSide P H)
    (hr : a.row a.J R) (he : P ∩ R = H) : Disjoint Q R := by
  obtain ⟨hh,hn⟩ := a.mem_sides.mp hh
  rcases hv with ⟨X,hx,hX,hk,hd⟩|h
  · exact (a.side_in b.wide.host hh hn b.apart hx hX (fun t => b.notP (t hk)) hd hr he).1
  exact b.apart.symm.mono_right (by by_contra! ht;exact h ⟨R,hr,he,ht⟩)

theorem visible_pair (hh : H ∈ a.sides P) (hg : G ∈ a.sides P)
    (hv : a.available P Q k H ∨ ¬a.extendsSide P H)
    (hu : a.available P Q k G ∨ ¬a.extendsSide P G)
    (hn : H ≠ G) : G = P \ H := by
  by_contra he
  have h := (a.mem_sides.mp hh).1
  have g := (a.mem_sides.mp hg).1
  obtain ⟨i,hi,ht⟩ := not_subset.mp (show ¬P ⊆ H ∪ G from fun hs => by
    have t : P \ H ⊆ G := fun _ h =>
      (mem_union.mp (hs (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
    have hu := a.meet_four b.wide.five (a.mem_sides.mp (b.wide.opp hh)).1 g (Ne.symm he)
    rw [inter_eq_left.mpr t] at hu
    have := b.six (b.wide.opp hh)
    omega)
  rw [mem_union,not_or] at ht
  have h' : 1 + a.u P H + a.u P G ≤ a.x a.J Q := by
    rw [a.trace_u b.wide.ground h,a.trace_u b.wide.ground g]
    exact a.two_classes b.other (b.wide.ground hi) (disjoint_left.mp b.apart hi)
      (fun _ hr e => ⟨b.visible hh hv hr e,fun hj => ht.1 (e ▸ mem_inter.mpr ⟨hi,hj⟩)⟩)
      (fun _ hr e => ⟨b.visible hg hu hr e,fun hj => ht.2 (e ▸ mem_inter.mpr ⟨hi,hj⟩)⟩)
      (fun _ _ e e' => hn (e.symm.trans e'))
  linarith only [h',b.heavy hh,b.heavy hg,a.pool_lt b.other b.big]

theorem one_available (hh : H ∈ a.sides P) (hg : G ∈ a.sides P)
    (hv : a.available P Q k H) (hu : a.available P Q k G) : H = G := by
  by_contra hn
  have e := b.visible_pair hh hg (Or.inl hv) (Or.inl hu) hn
  subst G
  obtain ⟨X,hx,hX,hk,_⟩ := hv
  obtain ⟨Y,hy,hY,hl,_⟩ := hu
  exact b.no_opposite hh ⟨X,hx,hX,hk⟩ ⟨Y,hy,hY,hl⟩

theorem none_here (hh : H ∈ a.sides P) (hn : ¬a.extendsSide P H)
    (hi : i ∈ H) (hg : G ∈ a.sides P) (hv : a.available P Q k G) : i ∉ G := by
  have hne : H ≠ G := by
    intro e
    obtain ⟨X,hx,hX,hk,_⟩ := hv
    exact hn ⟨X,hx,hX.trans e.symm,fun t => b.notP (t hk)⟩
  rw [b.visible_pair hh hg (Or.inr hn) (Or.inl hv) hne]
  exact fun h => (mem_sdiff.mp h).2 hi

end Outside

/-! ## An unmarked extension reserves an extra payment -/

namespace Outside
open Axes
variable {a : Six V I} {M : Fin 4 → Finset I} (b : a.Outside P M Q k)
variable {d e f g : Fin 4} {x y o w : Word}
include b

theorem extra (ho : a.openSide P k H) :
    2 ≤ a.x a.J P + a.amt a.J (fun R => Disjoint H R ∧ k ∈ R ∧ ¬Disjoint P R) := by
  obtain ⟨⟨X,hx,hX,ht⟩,hm⟩ := ho
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ht
  have hn : k ∉ X := fun h => hm ⟨X,hx,hX,h⟩
  rw [show (2:ℝ) = 1+1 by norm_num]
  refine (add_le_add (a.at_point hx b.site hn)
    (a.at_point b.wide.host (hx.sub.1 hj) hj')).trans ?_
  rw [a.pool b.wide.host,amt,amt,amt,amt,a.plus,a.plus]
  refine a.less fun R _ => ?_
  by_cases h : Disjoint X R
  · have ht : Disjoint H R := h.mono_left (hX ▸ inter_subset_right)
    have hu := disjoint_left.mp h hj
    by_cases d : Disjoint P R <;> simp [ht,h,hu,d,mark_le]
  by_cases d : Disjoint P R
  · simp [h,d,mark_le]
  simp [h,d,mark_nn]

theorem reserve (hi : i ∈ P) (ho : a.openSide P k H) (hi' : i ∈ H)
    (X : Fin 4 → Finset I) (t : Fin 4 → I)
    (hr : ∀ d, a.row a.J (X d))
    (ht : ∀ d, t d ∈ P ∧ t d ∉ X d ∧ i ∈ X d ∧ (k ∈ X d ∨ t d ∈ H))
    (hd : ∀ R, a.row a.J R → ∀ d e, pays (X d) (t d) R → pays (X e) (t e) R → d = e) :
    False := by
  have h := a.payments X t hr (fun d => ⟨b.wide.ground (ht d).1,(ht d).2.1⟩) hd
    (fun R => i ∉ R ∧ ¬Disjoint P R)
    (fun R _ d h => ⟨disjoint_left.mp h.1 (ht d).2.2.1,
      fun h' => disjoint_left.mp h' (ht d).1 h.2⟩)
    (fun R => Disjoint H R ∧ k ∈ R ∧ ¬Disjoint P R)
    (fun _ _ h => ⟨disjoint_left.mp h.1 hi',h.2.2⟩)
    (fun _ _ h d h' => ((ht d).2.2.2).elim
      (fun e => disjoint_left.mp h'.1 e h.2.1) (fun e => disjoint_left.mp h.1 e h'.2))
  rw [← a.bought b.wide.host hi] at h
  linarith only [h,b.extra ho,a.split b.wide.ground,a.cap]

end Outside

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

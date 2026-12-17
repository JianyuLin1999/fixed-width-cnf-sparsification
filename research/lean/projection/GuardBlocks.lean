import GuardColors

/-!
# The exact overhead for disjoint copies of a connected block
-/
namespace Robust.Guards
open Finset Flagship.Projected Robust.Explicit Robust.Design Robust.Cube
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] {k t d g w l : ℕ}
variable {H A B : Finset (Finset V)} {Z U E : Finset V} {f : Finset V → V} {C : Clause V} {F : CNF V}
variable [Fintype I] [DecidableEq I] {D : Finset (Finset V)} {P : Finset (I × V)}

theorem indep (hu : Uniform k (fun Z => Z ∈ D)) :
    independent (forbidden k D) = D := by
  ext Z
  rw [mem_independent]
  constructor
  · intro h
    exact (hu Z).mpr (fun E he hm => by_contra fun hn => h E (mem_forbidden.mpr ⟨hm,hn⟩) he)
  intro h E he hm
  exact (mem_forbidden.mp he).2 (hu.mono hm h)

theorem split (hu : Uniform k (fun Z => Z ∈ D)) :
    P ∈ forbidden k (layer I D) ↔ ∃ i : I, ∃ U ∈ forbidden k D, U.image (Prod.mk i) = P := by
  constructor
  · intro h
    obtain ⟨hp,hn⟩ := mem_forbidden.mp h
    rw [layer_mem] at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hx := mt (hu _).mpr hi
    push Not at hx
    obtain ⟨U,hU,hk,h'⟩ := hx
    refine ⟨i,U,mem_forbidden.mpr ⟨hk,h'⟩,eq_of_subset_of_card_le ?_ ?_⟩
    · exact image_subset_iff.mpr (fun v hv => row_mem.mp (hU hv))
    rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),hk,hp]
  rintro ⟨i,U,hU,rfl⟩
  obtain ⟨hk,hn⟩ := mem_forbidden.mp hU
  apply mem_forbidden.mpr
  rw [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he),hk]
  refine ⟨rfl,fun h => hn (hu.mono ?_ (layer_mem.mp h i))⟩
  exact fun v hv => row_mem.mpr (mem_image_of_mem _ hv)

theorem total [Nonempty I] (hu : Uniform k (fun Z => Z ∈ D)) (hk : 2 ≤ k)
    (hE : E ∈ forbidden k D) {G : CNF (I × V)} (he : Exact (forbidden k (layer I D)) G) :
    (forbidden k (layer I D)).card + Fintype.card I ≤ G.card := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by rw [(mem_forbidden.mp hE).1]; omega) (card_le_univ E))
  apply lower (c:=Prod.fst) (fun _ h => (mem_forbidden.mp h).1) hk _ _ he
  · intro W h
    obtain ⟨i,U,_,rfl⟩ := (split hu).mp h
    refine ⟨i,?_⟩
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    rfl
  · intro i
    refine ⟨_,(split hu).mpr ⟨i,E,hE,rfl⟩,?_⟩
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    rfl

omit [Fintype V] in
theorem map_insert {X : Type} {v : V} (φ : V → X) (h : U ⊆ insert v E) :
    U.image φ ⊆ insert (φ v) (E.image φ) := by
  rw [← image_insert]
  exact image_mono φ h

theorem blocks [Nonempty I] (hu : Uniform k (fun Z => Z ∈ D)) (hk : k < Fintype.card V)
    (hE : E ∈ forbidden k D) (hs : Spans (forbidden k D) {E}) :
    ∃ G : CNF (I × V), Exact (forbidden k (layer I D)) G ∧
      (∀ C ∈ G, C.card = k+1) ∧ G.card ≤ (forbidden k (layer I D)).card + Fintype.card I := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk)
  let R := (univ : Finset I).image fun i => E.image (Prod.mk i)
  have hr : R ⊆ forbidden k (layer I D) := by
    intro P hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (split hu).mpr ⟨i,E,hE,rfl⟩
  have hs' : Spans (forbidden k (layer I D)) R := by
    intro B hb hc Q hq
    obtain ⟨i,U,hU,rfl⟩ := (split hu).mp hq
    let A := (forbidden k D).filter fun W => W.image (Prod.mk i) ∈ B
    have he : {E} ⊆ A := singleton_subset_iff.mpr
      (mem_filter.mpr ⟨hE,hb (mem_image_of_mem _ (mem_univ i))⟩)
    have hh : Closed (forbidden k D) A := by
      intro W hw M hm v hv
      refine mem_filter.mpr ⟨hw,hc _ ((split hu).mpr ⟨i,W,hw,rfl⟩) _ (mem_filter.mp hm).2 (i,v) ?_⟩
      convert map_insert (Prod.mk i) hv using 1 <;> congr!
    exact (mem_filter.mp (hs A he hh hU)).2
  have hk' : k < Fintype.card (I × V) := by
    rw [Fintype.card_prod]
    exact hk.trans_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have h := fun U (hh : U ∈ forbidden k (layer I D)) => (mem_forbidden.mp hh).1
  obtain ⟨f,hf⟩ := orient hr hs' h hk'
  obtain ⟨G,hG,hW,hg⟩ := build h hf
  exact ⟨G,hG,hW,hg.trans (Nat.add_le_add_left (card_image_le.trans (card_univ.le)) _)⟩

end
end Robust.Guards

import ThirtyThreeSpectrum

/-!
# Complementary coordinate sides and the sizes of their faces
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}

structure BinarySides (Q : Finset I) (D : Finset (Finset I)) (d : ℕ) : Prop where
  size : Q.card = 2^d
  count : D.card = 2*d
  halves : ∀ A ∈ D, A ⊆ Q
  closed : ∀ A ∈ D, Q \ A ∈ D
  sep : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∃ A ∈ D, i ∈ A ∧ j ∉ A

variable {d : ℕ}

theorem BinarySides.selector (c : BinarySides Q D d)
    (p : Finset I → Prop) [DecidablePred p]
    (h : ∀ A ∈ D, p (Q \ A) ↔ ¬p A) : (D.filter p).card = d := by
  have he : (D.filter p).card = (D.filter fun A => ¬p A).card := by
    refine card_bij' (fun A _ => Q \ A) (fun A _ => Q \ A) ?_ ?_ ?_ ?_
    · intro A ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨c.closed A ha,fun hx => (h A ha).mp hx hp⟩
    · intro A ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨c.closed A ha,(h A ha).mpr hp⟩
    · exact fun A ha => Finset.sdiff_sdiff_eq_self (c.halves A (mem_filter.mp ha).1)
    · exact fun A ha => Finset.sdiff_sdiff_eq_self (c.halves A (mem_filter.mp ha).1)
  have ht := card_filter_add_card_filter_not (s:=D) p
  rw [←he,c.count] at ht
  omega

/-- A consistent partial choice extends to one side from each pair.
The chosen sides distinguish the labels, so every word occurs. -/
theorem BinarySides.face (c : BinarySides Q D d) (hs : E ⊆ D)
    (hd : ∀ A ∈ E, Q \ A ∉ E) :
    E.card ≤ d ∧ (cubeFace Q E).card = 2^(d - E.card) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by rw [c.size]; positivity)
  let p := fun A : Finset I => A ∈ E ∨ (Q \ A ∉ E ∧ i ∈ A)
  have he (A) (ha : A ∈ D) : p (Q \ A) ↔ ¬p A := by
    have h := hd A
    simp only [p,Finset.sdiff_sdiff_eq_self (c.halves A ha),mem_sdiff,hi,true_and]
    tauto
  let T := D.filter p
  have ht : T.card = d := c.selector p he
  have hx : E ⊆ T := fun A ha => mem_filter.mpr ⟨hs ha,Or.inl ha⟩
  refine ⟨(card_le_card hx).trans_eq ht,?_⟩
  let b := fun j : I => T.filter fun A => j ∈ A
  have hb : Set.InjOn b (Q : Set I) := by
    intro j hj k hk hjk
    by_contra hn
    obtain ⟨A,ha,hj',hk'⟩ := c.sep j hj k hk hn
    by_cases hp : p A
    · have hh : A ∈ b j := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hj'⟩
      exact hk' (mem_filter.mp (hjk ▸ hh : A ∈ b k)).2
    have hh : Q \ A ∈ b k := mem_filter.mpr ⟨mem_filter.mpr
      ⟨c.closed A ha,(he A ha).mpr hp⟩,mem_sdiff.mpr ⟨hk,hk'⟩⟩
    exact (mem_sdiff.mp (mem_filter.mp (hjk.symm ▸ hh : Q \ A ∈ b j)).2).2 hj'
  have hall : Q.image b = T.powerset := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ =>
      mem_powerset.mpr (filter_subset _ _)) ?_
    rw [card_image_of_injOn hb,card_powerset,ht,c.size]
  suffices (cubeFace Q E).card = (T \ E).powerset.card by
    rwa [card_powerset,card_sdiff_of_subset hx,ht] at this
  refine card_bij (fun j _ => b j) ?_ ?_ ?_
  · intro j hj
    refine mem_powerset.mpr fun A ha => ?_
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨ha,fun h' => (mem_filter.mp hj).2 A h' h⟩
  · exact fun _ hj _ hk => hb (mem_filter.mp hj).1 (mem_filter.mp hk).1
  · intro R hr
    have hu : R ∈ Q.image b := by
      rw [hall]
      exact mem_powerset.mpr ((mem_powerset.mp hr).trans sdiff_subset)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    refine ⟨j,mem_filter.mpr ⟨hj,fun A ha h => ?_⟩,rfl⟩
    exact (mem_sdiff.mp (mem_powerset.mp hr (mem_filter.mpr ⟨hx ha,h⟩))).2 ha

structure QuadCube (f : I → Finset V) (Q : Finset I) (K : Finset (Finset I)) : Prop where
  size : Q.card = 16
  count : K.card = 8
  half : ∀ A ∈ K, RowAt f Q A ∧ A.card = 8
  opp : ∀ A ∈ K, Q \ A ∈ K
  sep : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∃ A ∈ K, i ∈ A ∧ j ∉ A

theorem QuadCube.sides (c : QuadCube f Q K) : BinarySides Q K 4 :=
  ⟨c.size,c.count,fun A ha => (c.half A ha).1.sub.1,c.opp,c.sep⟩

theorem QuadCube.face (c : QuadCube f Q K) (hs : E ⊆ K)
    (hd : ∀ A ∈ E, Q \ A ∉ E) :
    E.card ≤ 4 ∧ (cubeFace Q E).card = 2^(4 - E.card) := c.sides.face hs hd

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import QuadCube

/-!
# Proper traces as faces of a complete binary cube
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
variable {n : ℕ} {u₀ : V}

structure FaceRows (f : I → Finset V) (Q : Finset I) (K : Finset (Finset I)) (n : ℕ) :
    Prop extends BinarySides Q K n where
  rows : ∀ A ∈ K, RowAt f Q A
  equal : ∀ A ∈ K, ∀ B ∈ K, A.card = B.card
  traces : ∀ R, RowAt f Q R → (R ∈ K ∨ 2 ≤ (octMiss K R).card) ∧
    2^n ≤ R.card * 2^(octMiss K R).card

namespace FaceRows

theorem exact_face (d : FaceRows f Q K n) (hr : RowAt f Q R) :
    R = cubeFace Q (octMiss K R) := by
  obtain ⟨i,hi⟩ := hr.ne
  have he (A) (ha : A ∈ octMiss K R) : Q \ A ∉ octMiss K R := by
    intro h
    have hx := (mem_filter.mp ha).2
    exact disjoint_left.mp (mem_filter.mp h).2
      (mem_sdiff.mpr ⟨hr.sub.1 hi,fun t => disjoint_left.mp hx t hi⟩) hi
  obtain ⟨hm,hc⟩ := d.face (E:=octMiss K R) (filter_subset _ _) he
  refine eq_of_subset_of_card_le (fun j hj => mem_filter.mpr ⟨hr.sub.1 hj,
    fun _ ha t => disjoint_left.mp (mem_filter.mp ha).2 t hj⟩) ?_
  rw [hc]
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(octMiss K R).card by positivity)
  rw [←pow_add,Nat.sub_add_cancel hm]
  exact (d.traces R hr).2

theorem away_size (d : FaceRows f Q K n) (hi : i ∈ Q) : (octAway K i).card = n := by
  apply d.selector
  intro A _
  simp [hi]

theorem neighbor (d : FaceRows f Q K n)
    (hi : i ∈ Q) (hp : P ∈ octAway K i) : ∃ j, OctNear Q K i P j := by
  let E := octAway K i
  have he : E.card = n := d.away_size hi
  have ht (A) (ha : A ∈ E) : Q \ A ∉ E :=
    fun h => (mem_filter.mp h).2 (mem_sdiff.mpr ⟨hi,(mem_filter.mp ha).2⟩)
  have hf := (d.face (E:=E) (filter_subset _ _) ht).2
  have hg := (d.face (E:=E.erase P) ((erase_subset _ _).trans (filter_subset _ _))
    (fun A ha h => ht A (mem_of_mem_erase ha) (mem_of_mem_erase h))).2
  have hn : 0 < n := he ▸ card_pos.mpr ⟨P,hp⟩
  rw [card_erase_of_mem hp,he,show n - (n - 1) = 1 by omega] at hg
  rw [he] at hf
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬cubeFace Q (E.erase P) ⊆ cubeFace Q E from
    fun h => by have := card_le_card h; norm_num at hf hg; omega)
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  have hu (B) (hb : B ∈ E) (h : j ∈ B) : B = P :=
    by_contra fun e => hn B (mem_erase.mpr ⟨e,hb⟩) h
  exact ⟨j,hj,by_contra fun h =>
    hj' (mem_filter.mpr ⟨hj,fun B hb t => h (hu B hb t ▸ t)⟩),hu⟩

theorem containers (d : FaceRows f Q K n) (hr : RowAt f Q R) (ht : R ∉ K) :
    ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ R ⊆ A ∧ R ⊆ B := by
  obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp ((d.traces R hr).1.resolve_left ht)
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  refine ⟨_,d.closed A ha,_,d.closed B hb,?_,fun _ h => mem_sdiff.mpr
    ⟨hr.sub.1 h,fun t => disjoint_left.mp ha' t h⟩,fun _ h => mem_sdiff.mpr
    ⟨hr.sub.1 h,fun t => disjoint_left.mp hb' t h⟩⟩
  intro e
  apply hne
  rw [←Finset.sdiff_sdiff_eq_self (d.halves _ ha),e,
    Finset.sdiff_sdiff_eq_self (d.halves _ hb)]

theorem single_hit (d : FaceRows f Q K n) (hi : i ∈ Q)
    (hj : OctNear Q K i P j) (hl : OctNear Q K i S l) (hr : RowAt f Q R)
    (hn : i ∉ R) (hjr : j ∈ R) (hlr : l ∈ R) : P = S := by
  by_contra hne
  have h (A) (ha : A ∈ K) (hu : R ⊆ A) : i ∈ A := by
    by_contra ht
    have hm : A ∈ octAway K i := mem_filter.mpr ⟨ha,ht⟩
    exact hne ((hj.uniq A hm (hu hjr)).symm.trans (hl.uniq A hm (hu hlr)))
  apply hn
  rw [d.exact_face hr]
  refine mem_filter.mpr ⟨hi,fun A ha ht => ?_⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  exact (mem_sdiff.mp (h _ (d.closed A ha) (fun _ hu =>
    mem_sdiff.mpr ⟨hr.sub.1 hu,fun t => disjoint_left.mp ha' t hu⟩))).2 ht

end FaceRows

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

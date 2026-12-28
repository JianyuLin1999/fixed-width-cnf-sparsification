import SeventeenEightSquare

/-!
# Directed tests at the three neighbors of a corner
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K D : Finset (Finset I)} {l p q r : I} {u₀ : V}

def octAway (K : Finset (Finset I)) (i : I) := K.filter fun A => i ∉ A

structure OctNear (Q : Finset I) (K : Finset (Finset I)) (i : I) (A : Finset I) (j : I) : Prop where
  mem : j ∈ Q
  hit : j ∈ A
  uniq : ∀ B ∈ octAway K i, j ∈ B → B = A

theorem OctAxes.away_size (d : OctAxes f Q K) (hi : i ∈ Q) : (octAway K i).card = 3 :=
  Sides.bought_three d.size d.half d.opp hi

theorem OctAxes.neighbor (d : OctAxes f Q K) (c : CubeSix Q K)
    (hi : i ∈ Q) (hp : P ∈ octAway K i) : ∃ j, OctNear Q K i P j := by
  let E := octAway K i
  have he : E.card = 3 := d.away_size hi
  have ht (A) (ha : A ∈ E) : Q \ A ∉ E :=
    fun h => (mem_filter.mp h).2 (mem_sdiff.mpr ⟨hi,(mem_filter.mp ha).2⟩)
  have hf := (c.face (E:=E) (filter_subset _ _) ht).2
  have hg := (c.face (E:=E.erase P) ((erase_subset _ _).trans (filter_subset _ _))
    (fun A ha h => ht A (mem_of_mem_erase ha) (mem_of_mem_erase h))).2
  rw [card_erase_of_mem hp,he] at hg
  rw [he] at hf
  obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬cubeFace Q (E.erase P) ⊆ cubeFace Q E from
    fun h => by have := card_le_card h; norm_num at hf hg; omega)
  obtain ⟨hj,hn⟩ := mem_filter.mp hj
  have hu (B) (hb : B ∈ E) (h : j ∈ B) : B = P :=
    by_contra fun e => hn B (mem_erase.mpr ⟨e,hb⟩) h
  exact ⟨j,hj,by_contra fun h =>
    hj' (mem_filter.mpr ⟨hj,fun B hb t => h (hu B hb t ▸ t)⟩),hu⟩

theorem OctAxes.containers (d : OctAxes f Q K) (a : Octet W w f T Q)
    (c : CubeSix Q K) (hr : RowAt f Q R) (ht : R.card ≤ 2) :
    ∃ A ∈ K, ∃ B ∈ K, A ≠ B ∧ R ⊆ A ∧ R ⊆ B := by
  obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp (d.two_missing a c hr ht)
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  refine ⟨_,d.opp A ha,_,d.opp B hb,?_,fun _ h => mem_sdiff.mpr
    ⟨hr.sub.1 h,fun t => disjoint_left.mp ha' t h⟩,fun _ h => mem_sdiff.mpr
    ⟨hr.sub.1 h,fun t => disjoint_left.mp hb' t h⟩⟩
  intro e
  apply hne
  rw [←Finset.sdiff_sdiff_eq_self (d.half _ ha).1.sub.1,e,
    Finset.sdiff_sdiff_eq_self (d.half _ hb).1.sub.1]

theorem OctAxes.single_hit (d : OctAxes f Q K) (a : Octet W w f T Q)
    (c : CubeSix Q K) (hi : i ∈ Q) (hp : P ∈ octAway K i) (hs : S ∈ octAway K i)
    (hj : OctNear Q K i P j) (hl : OctNear Q K i S l) (hr : RowAt f Q R)
    (hn : i ∉ R) (hjr : j ∈ R) (hlr : l ∈ R) : P = S := by
  by_contra hne
  have h (A) (ha : A ∈ K) (hu : R ⊆ A) : i ∈ A := by
    by_contra ht
    have hm : A ∈ octAway K i := mem_filter.mpr ⟨ha,ht⟩
    exact hne ((hj.uniq A hm (hu hjr)).symm.trans (hl.uniq A hm (hu hlr)))
  have h₄ : R.card ≠ 4 := fun ht => hn (h _ (d.four a hr ht) (Subset.rfl))
  have h₂ : R.card ≤ 2 := by
    have := a.no_three hr
    have := a.small _ hr
    omega
  obtain ⟨A,ha,B,hb,hab⟩ := one_lt_card.mp (d.two_missing a c hr h₂)
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hx (C) (hc : C ∈ K) (hd : Disjoint C R) : C ∈ octAway K i \ {P,S} := by
    have hm := h _ (d.opp C hc) (fun _ ht => mem_sdiff.mpr
      ⟨hr.sub.1 ht,fun hh => disjoint_left.mp hd hh ht⟩)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hc,(mem_sdiff.mp hm).2⟩,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact disjoint_left.mp hd hj.hit hjr
    exact disjoint_left.mp hd hl.hit hlr
  have ht := one_lt_card.mpr ⟨A,hx A ha ha',B,hx B hb hb',hab⟩
  rw [card_sdiff_of_subset (insert_subset hp (singleton_subset_iff.mpr hs)),
    d.away_size hi,card_insert_of_notMem (by simp [hne]),card_singleton] at ht
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

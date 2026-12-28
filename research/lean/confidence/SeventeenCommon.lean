import SeventeenSupport

/-!
# The cost of carrying an external label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

def through (W : Finset V) (f : I → Finset V) (Q : Finset I) (A : Finset I) (k : I) :=
  ∃ v ∈ living W f Q, omissions f Q v = A ∧ v ∉ f k

theorem Family.blocked (a : Family W w f T) (h : through W f Q A k)
    (hi : i ∈ Q \ A) : 1 ≤ mass w ((pool W f Q A ∩ f k) \ f i) := by
  obtain ⟨v,_,rfl,hv⟩ := h
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  have h : v ∈ f i := by_contra fun ht => hn (mem_omissions.mpr ⟨hi,ht⟩)
  have hk : k ∈ omissions f (insert k Q) v :=
    mem_omissions.mpr ⟨mem_insert_self _ _,hv⟩
  refine (a.unit _ i (mem_insert_of_mem hi) v h ⟨k,hk⟩).trans (a.mono ?_)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨core_anti ?_ hy,
    fun hx => hy' (core_in hi hx)⟩,core_in hk hy⟩,hy'⟩
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_omissions.mp hj
  exact mem_omissions.mpr ⟨mem_insert_of_mem h₁,h₂⟩

theorem Family.outside_charge (a : Family W w f T) (hq : RowAt f J Q)
    (hl : l ∈ J \ Q) (hk : k ∈ J \ Q) (hr : RowAt f J R)
    (hlr : l ∈ R) (hkr : k ∉ R) (he : Q ∩ R = A) :
    2 - extra W w f J Q ≤ mass w (pool W f Q A \ f k) := by
  have hu : 1 ≤ mass w (pool W f J Q \ f l) := by
    rw [pool_charge (mem_sdiff.mp hl).1]
    exact a.charge hq (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2
  have hv := a.charge hr (mem_sdiff.mp hk).1 hkr
  have hs : core W f R \ f k ⊆ (pool W f J Q ∩ f l) ∪ (pool W f Q A \ f k) := by
    intro v hw
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hw
    by_cases hh : v ∈ core W f Q
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr
        ⟨hh,fun h => hn (core_in (mem_sdiff.mp hk).1 h)⟩,core_in hlr hc⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_anti (he ▸ inter_subset_right) hc,hh⟩,hn⟩)
  have hd : Disjoint (pool W f J Q ∩ f l) (pool W f Q A \ f k) := by
    exact disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (mem_sdiff.mp hb).1).2 (mem_sdiff.mp (mem_inter.mp ha).1).1
  have hb := hv.trans (a.mono hs)
  have ht : mass w (pool W f J Q \ f l) + mass w (pool W f J Q ∩ f l) = extra W w f J Q := by
    rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
    rfl
  rw [mass,sum_union hd] at hb
  unfold mass at ht hu ⊢
  linarith only [hb,ht,hu]

theorem Family.extend_charge (a : Family W w f T) (hq : RowAt f J Q)
    (hl : l ∈ J \ Q) (hk : k ∈ J \ Q) (h : through W f Q A l) (hn : ¬ through W f Q A k) :
    2 - extra W w f J Q ≤ mass w (pool W f Q A \ f k) := by
  obtain ⟨v,hv,rfl,hvl⟩ := h
  have h₀ := (mem_filter.mp hv).2
  have hr : RowAt f J (omissions f J v) := by
    refine ⟨⟨filter_subset _ _,?_⟩,⟨l,mem_omissions.mpr ⟨(mem_sdiff.mp hl).1,hvl⟩⟩,v,rfl⟩
    obtain ⟨j,hj,hj'⟩ := h₀.some_out
    exact fun hh => hj' (mem_omissions.mpr ⟨hj,(mem_omissions.mp (hh (hq.sub.1 hj))).2⟩)
  exact a.outside_charge hq hl hk hr (mem_omissions.mpr ⟨(mem_sdiff.mp hl).1,hvl⟩)
    (fun hh => hn ⟨v,hv,rfl,(mem_omissions.mp hh).2⟩) (omissions_inside hq.sub.1 v).symm

theorem Failure.unique_extension (a : Failure W w f T J 4) (ho : ∀ i, Pure H W w T (f i))
    (hz : left W w f T J < 5) (hq : RowAt f J Q) (ha : 3 ≤ A.card) (hap : A ≠ Q)
    (hr : RowAt f J R) (hs : RowAt f J S) (he : Q ∩ R = A) (hg : Q ∩ S = A)
    (hrr : ¬ R ⊆ Q) (hss : ¬ S ⊆ Q) : R = S := by
  have dir (R S) (hr : RowAt f J R) (hs : RowAt f J S) (he : Q ∩ R = A)
      (hg : Q ∩ S = A) (hrr : ¬ R ⊆ Q) : S ⊆ R := by
    by_contra hh
    obtain ⟨k,hks,hkr⟩ := not_subset.mp hh
    obtain ⟨l,hlr,hlq⟩ := not_subset.mp hrr
    have hkq : k ∉ Q := fun h => hkr (mem_inter.mp (show k ∈ Q ∩ R by
      rw [he,←hg]; exact mem_inter.mpr ⟨h,hks⟩)).2
    have h₁ := a.fam.outside_charge hq (mem_sdiff.mpr ⟨hr.sub.1 hlr,hlq⟩)
      (mem_sdiff.mpr ⟨hs.sub.1 hks,hkq⟩) hr hlr hkr he
    have h₂ : A ⊆ Q := he ▸ inter_subset_left
    obtain ⟨i,hi,hni⟩ := not_subset.mp (show ¬ Q ⊆ A from fun h => hap (Subset.antisymm h₂ h))
    have h₃ : i ∉ S := fun h => hni (hg ▸ mem_inter.mpr ⟨hi,h⟩)
    have h₄ := (a.fam.charge hs (hq.sub.1 hi) h₃).trans (a.fam.mono
      (show core W f S \ f i ⊆ pool W f Q A ∩ f k from by
        intro v hv
        obtain ⟨hc,hn⟩ := mem_sdiff.mp hv
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨core_anti (hg ▸ inter_subset_right) hc,
          fun h => hn (core_in hi h)⟩,core_in hks hc⟩))
    have ht : mass w (pool W f Q A \ f k) + mass w (pool W f Q A ∩ f k) = extra W w f Q A := by
      rw [mass,mass,←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
        sdiff_union_inter]
      rfl
    have h₅ : RowAt f Q A := by
      obtain ⟨v,hv⟩ := hr.witness
      refine ⟨⟨h₂,fun h => hap (Subset.antisymm h₂ h)⟩,card_pos.mp (by omega),v,?_⟩
      rw [omissions_inside hq.sub.1,hv,he]
    have h₆ := a.fam.three_strict ho (a.separated.sub (h₂.trans hq.sub.1)) ha
    linarith only [ht,h₁,h₄,h₆,hz,left_drop (W:=W) (T:=T) (w:=w) hq (le_refl _),
      left_drop (W:=W) (T:=T) (w:=w) h₅ (le_refl _)]
  exact Subset.antisymm (dir S R hs hr hg he hss) (dir R S hr hs he hg hrr)

theorem Failure.short_union (a : Failure W w f T J 4) (hn : J.card = 17)
    (hr : R ⊆ J) (he : R.card ≤ 8) :
    mass w ((living W f J).filter fun v => omissions f J v ⊆ R) < 1 := by
  have ht : (J \ R).card = 17 - R.card := by rw [card_sdiff_of_subset hr,hn]
  have hu := a.fam.mono (show (living W f J).filter (fun v => omissions f J v ⊆ R) ⊆
      core W f (J \ R) \ core W f J from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hw,hp⟩ := mem_filter.mp hv
    obtain ⟨j,hj⟩ := hp.ne
    refine mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun i hi => ?_⟩,
      fun h => (mem_omissions.mp hj).2 (core_in (mem_omissions.mp hj).1 h)⟩
    exact by_contra fun h => (mem_sdiff.mp hi).2
      (hv' (mem_omissions.mpr ⟨(mem_sdiff.mp hi).1,h⟩)))
  by_contra! h
  have hx : left W w f T (J \ R) ≤ left W w f T J - (1:ℕ) := by
    have h₁ : 1 ≤ extra W w f J (J \ R) := h.trans hu
    unfold left
    push_cast
    linarith only [h₁,extra_add (W:=W) (w:=w) (f:=f) (show J \ R ⊆ J from sdiff_subset)]
  have hs := a.prior (by decide : 0 < 1) sdiff_subset (card_pos.mp (by omega)) hx
  omega

theorem Failure.through_mass (a : Failure W w f T J 4) (hn : J.card = 17)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hb : 5 ≤ Q.card) (hd : Disjoint P Q)
    (hk : k ∈ J \ (P ∪ Q)) (hi : i ∈ Q) :
    2 - extra W w f J P ≤ mass w ((living W f Q \ f k) \ f i) := by
  obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
  have hki : k ∉ P := fun h => hk' (mem_union_left _ h)
  have hkq : k ∉ Q := fun h => hk' (mem_union_right _ h)
  let D := pool W f J P
  have h₁ : 1 ≤ mass w (D \ f i) := by
    unfold D
    rw [pool_charge (hq.sub.1 hi)]
    exact a.fam.charge hp (hq.sub.1 hi) (fun h => disjoint_left.mp hd h hi)
  have h₂ : 1 ≤ mass w (D \ f k) := by
    unfold D
    rw [pool_charge hk]
    exact a.fam.charge hp hk hki
  have h₃ := a.fam.mono (show (D \ f i) ∩ (D \ f k) ⊆ (living W f Q \ f k) \ f i from by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_inter.mp hv
    obtain ⟨hD,hi'⟩ := mem_sdiff.mp hv
    have hh := (mem_sdiff.mp hv').2
    have hr := (hp.neighbor hD).1
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hD).1).1,
      ⟨⟨filter_subset _ _,?_⟩,⟨i,mem_omissions.mpr ⟨hi,hi'⟩⟩,v,rfl⟩⟩,hh⟩,hi'⟩
    intro hs
    have he : Q ≠ omissions f J v := fun e => hkq (e.symm ▸ mem_omissions.mpr ⟨hk,hh⟩)
    have hm := a.four_inter hn hq hr he
    rw [← omissions_inside hq.sub.1] at hm
    have := card_le_card hs
    omega)
  have h₄ : mass w ((D \ f i) ∪ (D \ f k)) ≤ extra W w f J P :=
    a.fam.mono (show (D \ f i) ∪ (D \ f k) ⊆ D from union_subset sdiff_subset sdiff_subset)
  unfold mass at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,(show (∑ v ∈ (D \ f i) ∪ (D \ f k), w v) + (∑ v ∈ (D \ f i) ∩ (D \ f k), w v) =
    (∑ v ∈ D \ f i, w v) + (∑ v ∈ D \ f k, w v) from sum_union_inter)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

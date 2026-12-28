import JointRefs

/-!
# Joint binomial moments of the trace partitions
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W : Finset V} {f : I → Finset V} {P Q R J : Finset I} {i : I} {t : ℕ}

theorem traceParts_unique (hn : P.Nonempty) (hq : Q ∈ traceParts W f J i)
    (hr : R ∈ traceParts W f J i) (hu : P ⊆ Q) (hv : P ⊆ R) : Q = R := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨a,_,rfl⟩ := mem_image.mp hq
  obtain ⟨b,_,rfl⟩ := mem_image.mp hr
  rw [((mem_filter.mp (hu hj)).2.symm.trans (mem_filter.mp (hv hj)).2)]

/-- Outside a reference cover, no varying vertex remains in the group. This
is equivalent to containment in a unique fiber of the trace map. -/
theorem traceParts_cover_iff (hs : P ⊆ J) (hn : P.Nonempty) :
    living W f P ⊆ f i ↔ ∃! Q, Q ∈ traceParts W f J i ∧ P ⊆ Q := by
  constructor
  · intro h
    have hu (j) (hj : j ∈ P) (k) (hk : k ∈ P) :
        traceKey W f J i j ⊆ traceKey W f J i k := by
      intro v hv
      obtain ⟨hv,hm⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨hv,fun he => (mem_sdiff.mp hv).2 (h ?_)⟩
      exact mem_filter.mpr ⟨(living_mem (mem_sdiff.mp hv).1).1,⟨filter_subset _ _,
        fun hx => (mem_omissions.mp (hx hk)).2 he⟩,⟨j,mem_omissions.mpr ⟨hj,hm⟩⟩,v,rfl⟩
    obtain ⟨j,hj⟩ := hn
    let Q := J.filter fun k => traceKey W f J i k = traceKey W f J i j
    have hq : Q ∈ traceParts W f J i :=
      mem_image.mpr ⟨_,mem_image_of_mem _ (hs hj),rfl⟩
    have hp : P ⊆ Q := fun k hk => mem_filter.mpr
      ⟨hs hk,Subset.antisymm (hu k hk j hj) (hu j hj k hk)⟩
    exact ⟨Q,⟨hq,hp⟩,fun _ hr => traceParts_unique ⟨j,hj⟩ hr.1 hq hr.2 hp⟩
  · rintro ⟨Q,⟨hq,hp⟩,_⟩
    exact (living_sub hp).trans (traceParts_living hq)

/-- Count the groups of size `t` lying in a single fiber at one reference. -/
theorem traceParts_choose (W : Finset V) (f : I → Finset V) (J : Finset I) (i : I)
    (ht : 0 < t) :
    (∑ Q ∈ traceParts W f J i, Q.card.choose t) =
      ((J.powersetCard t).filter fun P => living W f P ⊆ f i).card := by
  have hn {P : Finset I} (he : P.card = t) : P.Nonempty :=
    card_pos.mp (he.symm ▸ ht)
  have hd : (traceParts W f J i : Set (Finset I)).PairwiseDisjoint (powersetCard t) := by
    intro Q hq R hr hne
    refine disjoint_left.mpr fun P hp hp' => ?_
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hp
    exact hne (traceParts_unique (hn he) hq hr hs (mem_powersetCard.mp hp').1)
  have he : (traceParts W f J i).biUnion (powersetCard t) =
      ((J.powersetCard t).filter fun P => living W f P ⊆ f i) := by
    ext P
    rw [mem_biUnion,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨Q,hq,hp⟩
      obtain ⟨hs,ht'⟩ := mem_powersetCard.mp hp
      exact ⟨⟨hs.trans (traceParts_info hq).2.1,ht'⟩,
        (living_sub hs).trans (traceParts_living hq)⟩
    · rintro ⟨⟨hs,ht'⟩,hp⟩
      obtain ⟨Q,⟨hq,hu⟩,_⟩ := (traceParts_cover_iff hs (hn ht')).mp hp
      exact ⟨Q,hq,mem_powersetCard.mpr ⟨hu,ht'⟩⟩
  rw [← he,card_biUnion hd]
  simp only [card_powersetCard]

/-- Count incidences between reference labels and constant-trace groups. -/
theorem joint_moment (W : Finset V) (f : I → Finset V) (J : Finset I) (ht : 0 < t) :
    (∑ i ∈ J, ∑ Q ∈ traceParts W f J i, Q.card.choose t) =
      ∑ P ∈ J.powersetCard t, (jointRefs W f J P).card := by
  simp only [traceParts_choose W f J _ ht,jointRefs,card_filter]
  rw [sum_comm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

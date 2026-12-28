import QuadFaces

/-!
# Directed tests at a cube vertex in arbitrary dimension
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

namespace FaceRows

theorem spare (d : FaceRows f Q K n) (a : Family W w f T) (hi : i ∈ Q)
    {U : Finset V} (hu : U ⊆ f i \ core W f Q)
    (hd : ∀ A ∈ octAway K i, ∀ j, OctNear Q K i A j →
      1 ≤ mass w ((f i \ f j) \ U)) :
    mass w U + n ≤ left W w f T Q := by
  let E := octAway K i
  have hx (A) (ha : A ∈ E) : ∃ j, OctNear Q K i A j := d.neighbor hi ha
  let : Nonempty I := ⟨i⟩
  choose! g hg using hx
  let X (A) := (f i \ f (g A)) \ U
  have hdis : (E : Set (Finset I)).PairwiseDisjoint X := by
    intro A ha B hb hne
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨hvi,hva⟩ := mem_sdiff.mp (mem_sdiff.mp hv).1
    have hvb := (mem_sdiff.mp (mem_sdiff.mp hv').1).2
    have hn : i ∉ omissions f Q v := fun h => (mem_omissions.mp h).2 hvi
    have ht : g A ∈ omissions f Q v := mem_omissions.mpr ⟨(hg A ha).mem,hva⟩
    exact hne (d.single_hit hi (hg A ha) (hg B hb)
      ⟨⟨filter_subset _ _,fun h => hn (h hi)⟩,⟨_,ht⟩,v,rfl⟩ hn ht
      (mem_omissions.mpr ⟨(hg B hb).mem,hvb⟩))
  have hsum : (n:ℝ) ≤ mass w (E.biUnion X) := by
    rw [mass,sum_biUnion hdis]
    have h : (∑ _A ∈ E, (1:ℝ)) ≤ ∑ A ∈ E, ∑ v ∈ X A, w v :=
      sum_le_sum fun A ha => hd A ha _ (hg A ha)
    simpa [show E.card = n from d.away_size hi] using h
  have hsub : E.biUnion X ⊆ f i \ core W f Q := by
    refine biUnion_subset.mpr fun A ha v hv => ?_
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (mem_sdiff.mp hv).1
    exact mem_sdiff.mpr ⟨h₁,fun h => h₂ (core_in (hg A ha).mem h)⟩
  have hdu : Disjoint U (E.biUnion X) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hv'
    exact (mem_sdiff.mp h).2 hv
  have ht : mass w (U ∪ E.biUnion X) ≤ left W w f T Q := by
    refine (a.mono (union_subset hu hsub)).trans ?_
    have h : mass w (f i \ core W f Q) + mass w (core W f Q) ≤ T :=
      (sum_sdiff (core_in hi)).le.trans (a.weight i)
    exact le_sub_iff_add_le.mpr h
  rw [mass,sum_union hdu] at ht
  exact (add_le_add (le_refl _) hsum).trans ht

theorem small_corner (d : FaceRows f Q K n) (a : Family W w f T) (hi : i ∈ Q) :
    mass w ((living W f Q).filter fun v => i ∈ omissions f Q v ∧
      omissions f Q v ∉ K) + n ≤ left W w f T Q := by
  let F := K.filter fun A => i ∈ A
  have hh (A) (ha : A ∈ F) : Q \ A ∉ F :=
    fun h => (mem_sdiff.mp (mem_filter.mp h).2).2 (mem_filter.mp ha).2
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cubeFace Q F).card by
    rw [(d.face (E:=F) (filter_subset _ _) hh).2]
    exact pow_pos (by decide) _)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  let U := (living W f Q).filter fun v => i ∈ omissions f Q v ∧ omissions f Q v ∉ K
  have hu (v) (hv : v ∈ U) : ∃ A ∈ octAway K p, ∃ B ∈ octAway K p,
      A ≠ B ∧ omissions f Q v ⊆ A ∧ omissions f Q v ⊆ B := by
    obtain ⟨hv,hi',ht⟩ := mem_filter.mp hv
    obtain ⟨A,ha,B,hb,hne,ha',hb'⟩ := d.containers (mem_filter.mp hv).2 ht
    exact ⟨A,mem_filter.mpr ⟨ha,hp' _ (mem_filter.mpr ⟨ha,ha' hi'⟩)⟩,
      B,mem_filter.mpr ⟨hb,hp' _ (mem_filter.mpr ⟨hb,hb' hi'⟩)⟩,hne,ha',hb'⟩
  refine d.spare a hp (U:=U) ?_ ?_
  · intro v hv
    obtain ⟨A,ha,_,_,_,ha',_⟩ := hu v hv
    exact mem_sdiff.mpr ⟨by_contra fun ht =>
      (mem_filter.mp ha).2 (ha' (mem_omissions.mpr ⟨hp,ht⟩)),
      fun hx => (mem_omissions.mp (mem_filter.mp hv).2.1).2 (core_in hi hx)⟩
  intro A ha j hj
  have he := d.rows _ (d.closed A (mem_filter.mp ha).1)
  refine (a.charge he hj.mem (fun h => (mem_sdiff.mp h).2 hj.hit)).trans (a.mono ?_)
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨core_in (mem_sdiff.mpr ⟨hp,(mem_filter.mp ha).2⟩) hv,hv'⟩,fun h => ?_⟩
  obtain ⟨B,hb,C,hc,hne,hb',hc'⟩ := hu v h
  have ht : j ∈ omissions f Q v := mem_omissions.mpr ⟨hj.mem,hv'⟩
  exact hne ((hj.uniq B hb (hb' ht)).trans (hj.uniq C hc (hc' ht)).symm)

end FaceRows

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

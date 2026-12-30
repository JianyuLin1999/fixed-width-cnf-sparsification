import SixtyFiveCap

/-!
# Donors forced into the opposite pool by a large intersection
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.no_crossing (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hX : RowAt f J X) (hY : RowAt f J Y)
    (hp' : ¬P ⊆ X) (hx : ¬X ⊆ Y) (hy : ¬Y ⊆ P)
    (hs : A ⊆ P) (hs' : A ⊆ X) (hs'' : A ⊆ Y) :
    A.card ≤ 8 := by
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hp'
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hx
  obtain ⟨k,hk,hk'⟩ := not_subset.mp hy
  have h := a.cyclic_gain hp hX hY hi hi' hj hj' hk hk' hs hs' hs''
  by_cases hn : A.Nonempty
  · have hb : left W w f T A < 4 := by
      have he := extra_add (W:=W) (w:=w) (f:=f) (hs.trans hp.sub.1)
      unfold left at hz ⊢
      linarith only [hz,h,he]
    exact (a.count_restriction hw hr hc ho _).trans (at_most_eight (a.remaining hn) hb)
  simp [not_nonempty_iff_eq_empty.mp hn]

/-- Suppose X meets Q in a large trace A and extends outside Q while
avoiding P. Any donor inducing a trace containing A on Q must also avoid
P. This uses all three cyclic differences, including the nested case. -/
theorem Family.no_second_side (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hq : RowAt f J Q) (hX : RowAt f J X) (hY : RowAt f J Y)
    (hqX : ¬Q ⊆ X) (hxQ : ¬X ⊆ Q) (hqY : ¬Q ⊆ Y)
    (hn : 9 ≤ A.card) (ha : A ⊆ Q) (ha' : A ⊆ X) (ha'' : A ⊆ Y) :
    Y ⊆ Q ∨ Y = X := by
  by_cases ht : Y ⊆ Q
  · exact Or.inl ht
  right
  apply Subset.antisymm
  · by_contra hy
    have := a.no_crossing hw hr hc ho hz hq hY hX hqY hy hxQ ha ha'' ha'
    omega
  by_contra hx
  have := a.no_crossing hw hr hc ho hz hq hX hY hqX hx ht ha ha' ha''
  omega

/-- A donor whose trace contains A must lie in the part of the opposite
pool missing any prescribed b in Q outside A. -/
theorem Family.forced_exception (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 7)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hX : RowAt f J X)
    (hd : Disjoint P Q) (hd' : Disjoint P X)
    (hxQ : ¬X ⊆ Q) (ha : RowAt f Q A) (he : A = Q ∩ X)
    (hn : 9 ≤ A.card) (hy : left W w f T Q < 6) (hs : RowAt f Q S)
    {b : I} (hb' : b ∈ Q) (hb'' : b ∉ A) {v : V}
    (hv : v ∈ pool W f Q S) (hsub : A ⊆ omissions f Q v) :
    v ∈ pool W f J P ∩ f b := by
  have hvQ := (hs.neighbor hv).1
  have cost := a.nine_price hw hr hc ho hn
  have eq : omissions f Q v = A := by
    apply Subset.antisymm _ hsub
    intro i hi
    by_contra hi'
    obtain ⟨u,hu⟩ := ha.witness
    have hr' : RowAt f (omissions f Q v) A := by
      refine ⟨⟨hsub,fun t => hi' (t hi)⟩,ha.ne,u,?_⟩
      rw [omissions_inside hvQ.sub.1,hu,inter_eq_right.mpr hsub]
    linarith only [hy,cost,a.price_drop hvQ,a.price_drop hr']
  have hvb : v ∈ f b := by
    by_contra h
    exact hb'' (eq ▸ mem_omissions.mpr ⟨hb',h⟩)
  have hvW := (mem_core.mp (mem_sdiff.mp hv).1).1
  have hvJ : v ∉ core W f J := fun h => (mem_sdiff.mp hv).2 (core_anti hq.sub.1 h)
  let Y := omissions f J v
  have haY : A ⊆ Y := by
    rw [omissions_inside hq.sub.1] at hsub
    exact hsub.trans inter_subset_right
  have hqY : ¬Q ⊆ Y := fun h => (mem_omissions.mp (h hb')).2 hvb
  have hY : RowAt f J Y :=
    ⟨⟨filter_subset _ _,fun h => hqY (hq.sub.1.trans h)⟩,ha.ne.mono haY,v,rfl⟩
  have hqX : ¬Q ⊆ X := fun h => hb'' (he.symm ▸ mem_inter.mpr ⟨hb',h hb'⟩)
  have haX : A ⊆ X := he.symm ▸ inter_subset_right
  have hdY : Disjoint P Y := by
    rcases a.no_second_side hw hr hc ho hz hq hX hY hqX hxQ hqY hn ha.sub.1 haX haY with h|h
    · exact hd.mono_right h
    rwa [h]
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_core.mpr ⟨hvW,fun i hi => ?_⟩,hvJ⟩,hvb⟩
  by_contra h
  exact disjoint_left.mp hdY hi (mem_omissions.mpr ⟨hp.sub.1 hi,h⟩)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

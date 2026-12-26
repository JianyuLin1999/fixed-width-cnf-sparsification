import SplitGraph

/-!
# A unit directed difference splits a family into two cheaper subfamilies
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j : I}

/-- Directed distances between different labels are always at least one. -/
theorem Family.directed (h : Family W w f T) (hne : i ≠ j) :
    1 ≤ mass w (f i \ f j) := by
  have aux {u v : I} (hs : ¬ f v ⊆ f u) : 1 ≤ mass w (f u \ f v) := by
    obtain ⟨x,hv,hu⟩ := not_subset.mp hs
    have hi : v ∈ ({u,v} : Finset I) := by simp
    have hj : u ∈ omissions f {u,v} x := mem_omissions.mpr ⟨by simp,hu⟩
    exact (h.unit _ _ hi x hv ⟨_,hj⟩).trans
      (h.mono (sdiff_subset_sdiff (core_in hj) Subset.rfl))
  apply aux
  intro hs
  have ht := aux (show ¬ f i ⊆ f j from fun he => hne (h.inj (Subset.antisymm he hs)))
  rw [sdiff_eq_empty_iff_subset.mpr hs,mass,sum_empty] at ht
  norm_num at ht

theorem Family.directed_left (h : Family W w f T) (hi : i ∈ J) (hj : j ∈ J) :
    mass w (f i \ f j) ≤ left W w f T J := by
  have he := h.mono (sdiff_subset_sdiff (Subset.refl (f i)) (core_in (f:=f) (W:=W) hj))
  have ht : mass w (f i \ core W f J) + mass w (core W f J) = mass w (f i) :=
    sum_sdiff (core_in hi)
  unfold left
  linarith [h.weight i]

/-- A charge of one inside a set costing at most one uses every positive point. -/
theorem Family.forced (h : Family W w f T) (hu : U ⊆ S) (hu' : 1 ≤ mass w U)
    (hs : mass w S ≤ 1) {a : V} (ha : a ∈ S) (hp : 0 < w a) : a ∈ U := by
  by_contra he
  have hl : U ⊆ S.erase a :=
    fun v hv => mem_erase.mpr ⟨fun hva => he (hva ▸ hv),hu hv⟩
  have hh := h.mono hl
  have ht : mass w (S.erase a) + w a = mass w S := sum_erase_add _ _ ha
  linarith

theorem Family.unit_split (h : Family W w f T) (hi : i ∈ J) (hj : j ∈ J)
    (hne : i ≠ j) (hu : mass w (f i \ f j) ≤ 1) :
    ∃ P Q, P ⊂ J ∧ Q ⊂ J ∧ P.Nonempty ∧ Q.Nonempty ∧ J.card = P.card + Q.card ∧
      left W w f T P ≤ left W w f T J - 1 ∧ left W w f T Q ≤ left W w f T J - 1 := by
  let P := J.filter fun k => f j \ f i ⊆ f k
  let Q := J \ P
  have hs : P ⊆ J := filter_subset _ _
  have hk : j ∈ P := mem_filter.mpr ⟨hj,sdiff_subset⟩
  have hn : ¬ f j ⊆ f i := by
    intro he
    have ht := h.directed hne.symm
    rw [sdiff_eq_empty_iff_subset.mpr he,mass,sum_empty] at ht
    norm_num at ht
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hn
  have he : i ∉ P := fun hh => hb' ((mem_filter.mp hh).2 (mem_sdiff.mpr ⟨hb,hb'⟩))
  have hq : i ∈ Q := mem_sdiff.mpr ⟨hi,he⟩
  refine ⟨P,Q,⟨hs,fun hh => he (hh hi)⟩,⟨sdiff_subset,fun hh =>
    (mem_sdiff.mp (hh hj)).2 hk⟩,⟨j,hk⟩,⟨i,hq⟩,?_,?_,?_⟩
  · unfold Q
    rw [card_sdiff_of_subset hs, Nat.add_sub_of_le (card_le_card hs)]
  · have hx : ¬ f i ⊆ f j := by
      intro hc
      have ht := h.directed hne
      rw [sdiff_eq_empty_iff_subset.mpr hc,mass,sum_empty] at ht
      norm_num at ht
    obtain ⟨a,ha,ha'⟩ := not_subset.mp hx
    have hja : j ∈ omissions f J a := mem_omissions.mpr ⟨hj,ha'⟩
    have hl : 1 ≤ extra W w f J P := by
      refine (h.unit _ _ hi a ha ⟨_,hja⟩).trans (h.mono ?_)
      intro v hv
      obtain ⟨hh,ht⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_core.mpr ⟨(mem_core.mp hh).1,fun k hkp =>
        (mem_filter.mp hkp).2 (mem_sdiff.mpr ⟨core_in hja hh,ht⟩)⟩,
        fun h' => ht (core_in hi h')⟩
    unfold left
    linarith [extra_add (W:=W) (f:=f) (w:=w) hs]
  · have hib : i ∈ omissions f J b := mem_omissions.mpr ⟨hi,hb'⟩
    have hc := h.unit _ _ hj b hb ⟨_,hib⟩
    have hl : 1 ≤ extra W w f J Q := by
      let E := core W f (omissions f J b) \ f j
      have hm : E ⊆ f i \ f j := sdiff_subset_sdiff (core_in hib) Subset.rfl
      let X := E.filter fun v => 0 < w v
      have ht : mass w X = mass w E := by
        unfold X mass
        rw [sum_filter]
        exact sum_congr rfl fun v _ => by
          split
          · rfl
          · exact le_antisymm (h.pos _) (le_of_not_gt ‹_›)
      refine (hc.trans ht.ge).trans (h.mono ?_)
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,?_⟩,
        fun hx => (mem_sdiff.mp hv).2 (core_in hj hx)⟩
      intro k hk'
      obtain ⟨hkj,hkp⟩ := mem_sdiff.mp hk'
      have hh : ¬ f j \ f i ⊆ f k := fun ha => hkp (mem_filter.mpr ⟨hkj,ha⟩)
      obtain ⟨u,hh,huk⟩ := not_subset.mp hh
      obtain ⟨huj,hui⟩ := mem_sdiff.mp hh
      have hio : i ∈ omissions f J u := mem_omissions.mpr ⟨hi,hui⟩
      have huo : k ∈ omissions f J u := mem_omissions.mpr ⟨hkj,huk⟩
      have hf := h.forced (sdiff_subset_sdiff (core_in hio) (Subset.refl (f j)))
        (h.unit _ _ hj u huj ⟨_,hio⟩) hu (hm hv) hv'
      exact core_in huo (mem_sdiff.mp hf).1
    unfold left
    linarith [extra_add (W:=W) (f:=f) (w:=w) (show Q ⊆ J from sdiff_subset)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

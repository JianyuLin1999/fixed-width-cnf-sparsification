import ThirtyThreeCornerPure

/-!
# Opposite markings would exceed the strictly internal weight bound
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

theorem Octet.corner_extended (b : Octet W w f T Q)
    (hn : mass w ((living W f J).filter fun v => omissions f J v ⊂ Q) < 1)
    (hq : RowAt f J Q) (hp : RowAt f Q P) (he : P.card = 4)
    (hr : RowAt f Q R) (hg : R.card = 4) (hne : P ≠ R) :
    ∃ A, (A = P ∨ A = R) ∧ ∃ j ∈ J \ Q, through W f Q A j := by
  by_contra! ht
  have hv (A) (hh : A = P ∨ A = R) (ha : RowAt f Q A) (hf : A.card = 4) :
      1/2 < mass w (octShort W f J Q A) := by
    refine lt_of_lt_of_le (b.four_mass ha hf) (b.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hu⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hv,hu,fun i hi => ?_⟩
    obtain ⟨hi,hv'⟩ := mem_omissions.mp hi
    exact by_contra fun h => ht A hh i (mem_sdiff.mpr ⟨hi,h⟩) ⟨v,hv,hu,hv'⟩
  linarith only [hv P (Or.inl rfl) hp he,hv R (Or.inr rfl) hr hg,
    b.fam.corner_short hn hq hne]

theorem OctAxes.corner_heavy (d : OctAxes f Q K) (b : Octet W w f T Q)
    (c : CubeSix Q K)
    (hz : left W w f T J < 5)
    (hq : RowAt f J Q) (hp : P ∈ K)
    (hl : l ∈ J \ Q) (ht : through W f Q P l) (ht' : through W f Q (Q \ P) l) :
    1/2 < mass w (octShort W f J Q P) := by
  obtain ⟨hr,he⟩ := d.half P hp
  obtain ⟨i,hi⟩ := hr.ne
  have hiq := hr.sub.1 hi
  let U := (living W f Q).filter fun v =>
    i ∈ omissions f Q v ∧ (omissions f Q v).card ≤ 2
  have hh : 1 ≤ mass w (octShort W f J Q P ∪ U) := by
    refine (b.fam.blocked ht' (mem_sdiff.mpr ⟨hiq,fun h => (mem_sdiff.mp h).2 hi⟩)).trans
      (b.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    obtain ⟨hy,hd⟩ := (d.half _ (d.opp P hp)).1.neighbor hv
    have hc : v ∈ living W f Q :=
      mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hy⟩
    by_cases ht₀ : (omissions f Q v).card = 4
    · have hu : omissions f Q v = P := eq_of_subset_of_card_le
        (fun _ h => by_contra fun h' => disjoint_left.mp hd (mem_sdiff.mpr ⟨hy.sub.1 h,h'⟩) h)
        (he.trans ht₀.symm).le
      exact mem_union_left _ (b.corner_pure hz hq he hl ht hc hu hw)
    have := b.no_three hy
    have := b.small _ hy
    exact mem_union_right _ (mem_filter.mpr ⟨hc,mem_omissions.mpr ⟨hiq,hv'⟩,by omega⟩)
  have hx : Disjoint (octShort W f J Q P) U := by
    refine disjoint_left.mpr fun _ h h' => ?_
    have h₂ := (mem_filter.mp h').2.2
    rw [(mem_filter.mp h).2.1,he] at h₂
    omega
  rw [mass,sum_union hx] at hh
  change 1 ≤ mass w (octShort W f J Q P) + mass w U at hh
  have ht₁ : mass w U + 3 ≤ left W w f T Q := d.small_corner b c hiq
  linarith only [ht₁,hh,b.low]

theorem OctAxes.corner_unmarked (d : OctAxes f Q K) (b : Octet W w f T Q)
    (c : CubeSix Q K)
    (hn : mass w ((living W f J).filter fun v => omissions f J v ⊂ Q) < 1) (hz : left W w f T J < 5)
    (hq : RowAt f J Q) (hl : l ∈ J \ Q) :
    ∃ p ∈ Q, ∀ A ∈ K, p ∈ A → ¬ through W f Q A l := by
  let E := K.filter fun A => through W f Q A l
  have he (A) (ha : A ∈ E) : Q \ A ∉ E := by
    intro h
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp h
    have hr := (d.half A ha).1
    have hne : A ≠ Q \ A := by
      obtain ⟨i,hi⟩ := hr.ne
      exact fun e => (mem_sdiff.mp (e ▸ hi : i ∈ Q \ A)).2 hi
    have hu := d.corner_heavy b c hz hq ha hl ha' hb'
    have hv := d.corner_heavy b c hz hq hb hl hb' (by
      rw [Finset.sdiff_sdiff_eq_self hr.sub.1]
      exact ha')
    linarith only [hu,hv,b.fam.corner_short hn hq hne]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cubeFace Q E).card by
    rw [(c.face (E:=E) (filter_subset _ _) he).2]
    exact pow_pos (by decide) _)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨p,hp,fun A ha h t => hp' A (mem_filter.mpr ⟨ha,t⟩) h⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

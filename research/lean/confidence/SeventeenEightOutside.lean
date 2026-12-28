import SeventeenEightSpare

/-!
# External supports of four-element traces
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

def octShort (W : Finset V) (f : I → Finset V) (J Q P : Finset I) :=
  (living W f Q).filter fun v => omissions f Q v = P ∧ omissions f J v ⊆ Q

theorem Failure.oct_short (a : Failure W w f T J 4) (hn : J.card = 17)
    (hq : RowAt f J Q) (he : Q.card = 8) (hne : P ≠ R) :
    mass w (octShort W f J Q P) + mass w (octShort W f J Q R) < 1 := by
  have hd : Disjoint (octShort W f J Q P) (octShort W f J Q R) :=
    disjoint_left.mpr fun _ h h' =>
      hne ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h').2.1)
  have hs (A) : octShort W f J Q A ⊆ (living W f J).filter fun v => omissions f J v ⊆ Q :=
    fun _ h => mem_filter.mpr ⟨living_sub hq.sub.1 (mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  rw [mass,mass,←sum_union hd]
  exact lt_of_le_of_lt (a.fam.mono (union_subset (hs P) (hs R))) (a.short_union hn hq.sub.1 he.le)

theorem Octet.oct_extended (b : Octet W w f T Q)
    (a : Failure W w f T J 4) (hn : J.card = 17)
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
    a.oct_short hn hq b.size hne]

theorem Failure.oct_pure (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 5)
    (hq : RowAt f J Q) (he : P.card = 4) (hne : P ≠ Q)
    (hl : l ∈ J \ Q) (ht : through W f Q P l)
    (hv : u₀ ∈ living W f Q) (hu : omissions f Q u₀ = P) (hw : u₀ ∈ f l) :
    u₀ ∈ octShort W f J Q P := by
  obtain ⟨v,hv',ht',hv₀⟩ := ht
  refine mem_filter.mpr ⟨hv,hu,?_⟩
  by_contra hs
  have hh : l ∈ omissions f J v := mem_omissions.mpr ⟨(mem_sdiff.mp hl).1,hv₀⟩
  have hr := a.unique_extension ho hz hq (show 3 ≤ P.card by omega) hne
    (mem_filter.mp (living_sub hq.sub.1 hv')).2 (mem_filter.mp (living_sub hq.sub.1 hv)).2
    ((omissions_inside hq.sub.1 v).symm.trans ht') ((omissions_inside hq.sub.1 u₀).symm.trans hu)
    (fun h => (mem_sdiff.mp hl).2 (h hh)) hs
  exact (mem_omissions.mp (hr ▸ hh : l ∈ omissions f J u₀)).2 hw

theorem OctAxes.short_heavy (d : OctAxes f Q K) (b : Octet W w f T Q)
    (c : CubeSix Q K) (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hz : left W w f T J < 5)
    (hq : RowAt f J Q) (hp : P ∈ K)
    (hl : l ∈ J \ Q) (ht : through W f Q P l) (ht' : through W f Q (Q \ P) l) :
    1/2 < mass w (octShort W f J Q P) := by
  obtain ⟨hr,he⟩ := d.half P hp
  obtain ⟨i,hi⟩ := hr.ne
  have hiq := hr.sub.1 hi
  let U := (living W f Q).filter fun v =>
    i ∈ omissions f Q v ∧ (omissions f Q v).card ≤ 2
  have hh : 1 ≤ mass w (octShort W f J Q P ∪ U) := by
    refine (a.fam.blocked ht' (mem_sdiff.mpr ⟨hiq,fun h => (mem_sdiff.mp h).2 hi⟩)).trans
      (a.fam.mono ?_)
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
      exact mem_union_left _ (a.oct_pure ho hz hq he (ne_of_ssubset hr.sub) hl ht hc hu hw)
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

theorem OctAxes.unmarked (d : OctAxes f Q K) (b : Octet W w f T Q)
    (c : CubeSix Q K) (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5)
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
    have hu := d.short_heavy b c a ho hz hq ha hl ha' hb'
    have hv := d.short_heavy b c a ho hz hq hb hl hb' (by
      rw [Finset.sdiff_sdiff_eq_self hr.sub.1]
      exact ha')
    linarith only [hu,hv,a.oct_short hn hq b.size hne]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (cubeFace Q E).card by
    rw [(c.face (E:=E) (filter_subset _ _) he).2]
    exact pow_pos (by decide) _)
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨p,hp,fun A ha h t => hp' A (mem_filter.mpr ⟨ha,t⟩) h⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

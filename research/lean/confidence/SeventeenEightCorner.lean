import SplitFiveStar
import SeventeenEightOutside

/-!
# Contradiction at a corner missed by every marked half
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

theorem OctAxes.no_corner (d : OctAxes f Q K) (b : Octet W w f T Q)
    (c : CubeSix Q K) (a : Failure W w f T J 4)
    (hn : J.card = 17) (hz : left W w f T J < 5) (hq : RowAt f J Q)
    (hl : l ∈ J \ Q) (hp : p ∈ Q)
    (hp' : ∀ A ∈ K, p ∈ A → ¬ through W f Q A l)
    (hr : RowAt f Q R) (hpr : p ∈ R) (ht : through W f Q R l) : False := by
  have h₄ : R.card ≠ 4 := fun h => hp' R (d.four b hr h) hpr ht
  have h₂ : R.card ≤ 2 := by
    have := b.no_three hr
    have := b.small _ hr
    omega
  obtain ⟨A,ha,B,hb,hne,ha',hb'⟩ := d.containers b c hr h₂
  obtain ⟨D,hd,i,hi,hi'⟩ := b.oct_extended a hn hq (d.half A ha).1 (d.half A ha).2
    (d.half B hb).1 (d.half B hb).2 hne
  have hm : D ∈ K ∧ R ⊆ D := by
    rcases hd with rfl|rfl
    · exact ⟨ha,ha'⟩
    exact ⟨hb,hb'⟩
  have hx := b.fam.extend_charge hq hi hl hi' (hp' D hm.1 (hm.2 hpr))
  have hu : mass w (pool W f Q D \ f l) + 3 ≤ left W w f T Q := by
    refine d.spare b c hp ?_ ?_
    · intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp (mem_sdiff.mp hv).1
      exact mem_sdiff.mpr ⟨core_in (hm.2 hpr) hv,hv'⟩
    intro C hc j hj
    by_cases h : j ∈ R
    · have hg := (d.half _ (d.opp _ (mem_filter.mp hc).1)).1
      refine (b.fam.charge hg hj.mem (fun t => (mem_sdiff.mp t).2 hj.hit)).trans (b.fam.mono ?_)
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨core_in (mem_sdiff.mpr ⟨hp,(mem_filter.mp hc).2⟩) hv,hv'⟩,fun t => ?_⟩
      exact hv' (core_in (hm.2 h) (mem_sdiff.mp (mem_sdiff.mp t).1).1)
    refine (b.fam.blocked ht (mem_sdiff.mpr ⟨hj.mem,h⟩)).trans (b.fam.mono ?_)
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_in hpr (mem_sdiff.mp hv).1,hv'⟩,
      fun t => (mem_sdiff.mp t).2 hw⟩
  linarith only [hu,hx,hz,left_drop (W:=W) (w:=w) (T:=T) hq (le_refl _)]

theorem Failure.oct_exterior (a : Failure W w f T J 4)
    (hn : J.card = 17) (hz : left W w f T J < 5) (hq : RowAt f J Q) (he : Q.card = 8) :
    ∃ l ∈ J \ Q, ∀ p ∈ Q, ∃ R, RowAt f Q R ∧ p ∈ R ∧ through W f Q R l := by
  have h₃ (S) (hr : RowAt f J S) (hs : 5 ≤ S.card) : extra W w f J S < 2 := by
    have hm : 3 ≤ left W w f T S := by
      by_contra! ht
      have := a.fam.four_below_three ht
      omega
    linarith only [hm,hz,left_drop (T:=T) (W:=W) (w:=w) hr (le_refl _)]
  obtain ⟨P,hp,hd,hb⟩ : ∃ P, RowAt f J P ∧ Disjoint Q P ∧ 5 ≤ P.card := by
    by_contra! hh
    have hm := a.fam.cover hq (b:=4) (fun S hs hd => by
      have := hh S hs hd
      exact_mod_cast (show S.card ≤ 4 by omega))
    rw [hn,he] at hm
    norm_num at hm
    linarith only [hm,h₃ Q hq (by omega)]
  obtain ⟨l,hl,hl'⟩ := not_subset.mp (show ¬ J ⊆ P ∪ Q from by
    intro hs
    have := (card_le_card hs).trans (card_union_le P Q)
    have := a.eight_row hn hp
    omega)
  refine ⟨l,mem_sdiff.mpr ⟨hl,fun h => hl' (mem_union_right _ h)⟩,fun p hp' => ?_⟩
  have hm := a.through_mass hn hp hq (by omega) hd.symm (mem_sdiff.mpr ⟨hl,hl'⟩) hp'
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show ((living W f Q \ f l) \ f p) ≠ ∅ from by
    intro h
    rw [h,mass,sum_empty] at hm
    linarith only [hm,h₃ P hp hb])
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hw⟩ := mem_sdiff.mp hv
  exact ⟨_,(mem_filter.mp hv).2,mem_omissions.mpr ⟨hp',hv'⟩,v,hv,rfl,hw⟩

theorem Failure.oct_contra (a : Failure W w f T J 4)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17)
    (hz : left W w f T J < 5) (hq : RowAt f J Q) (b : Octet W w f T Q) : False := by
  obtain ⟨K,hk,hh,hc⟩ := b.pairs
  have d : OctAxes f Q K := ⟨hk,hh,hc⟩
  have c := d.cube b (fun i => (ho i).1)
  obtain ⟨l,hl,h⟩ := a.oct_exterior hn hz hq b.size
  obtain ⟨p,hp,hp'⟩ := d.unmarked b c a ho hn hz hq hl
  obtain ⟨R,hr,hpr,ht⟩ := h p hp
  exact d.no_corner b c a hn hz hq hl hp hp' hr hpr ht

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

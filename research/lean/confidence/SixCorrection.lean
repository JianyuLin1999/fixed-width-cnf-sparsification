import SixClasses
import SixFit

/-!
# A four-point complement controls the other eight-traces
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}

namespace Six
variable (a : Six V I)
variable {A B C D E F G H J K L P Q R S U X Y Z : Finset I} {i j k p q : I}

theorem contain_eight (hz : a.z P < 5) (hn : P.card = 12)
    (hh : a.row P H) (he : H.card = 8)
    (hr : a.row P R) (hr' : R.card = 8) (hne : R ≠ H) : P \ H ⊆ R := by
  have hu := card_le_card (union_subset hh.sub.1 hr.sub.1)
  have hm := a.meet_four hz hh hr hne.symm
  have ht := card_union_add_card_inter H R
  have e : H ∪ R = P := eq_of_subset_of_card_le (union_subset hh.sub.1 hr.sub.1) (by omega)
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  rw [← e] at hi
  exact (mem_union.mp hi).resolve_left hi'

theorem add_eights (hz : a.z P < 5) (hn : P.card = 12)
    (hh : a.row P H) (he : H.card = 8) (hb : a.row P (P \ H)) :
    a.β (P \ H) + a.u P (P \ H) + a.eights P ≤ a.β P + a.u P H := by
  rw [a.beta_split hb.sub.1 hb.ne,add_assoc,add_assoc]
  apply add_le_add_right
  have he' : (P \ H).card = 4 := by rw [card_sdiff_of_subset hh.sub.1,he,hn]
  unfold eights u amt
  rw [a.plus,a.plus]
  refine a.less fun R hr => ?_
  by_cases h : R = P \ H
  · subst R
    have ne : P \ H ≠ H := fun e => by rw [e,he] at he'; omega
    simp [he',ne]
  by_cases h' : R = H
  · subst R; simp [he,h,mark_nn]
  by_cases e : R.card = 8
  · simp [h,h',e,a.contain_eight hz hn hh he hr e h']
  simp [e,h,h',mark_nn]

theorem opposite_four (hh : a.row P H) (hb : a.row P (P \ H))
    (b : a.Square (P \ H)) : 2 ≤ a.x P H + a.u P (P \ H) := by
  have ht : (P.card:ℝ) - H.card ≤ 2 * a.x P H + 2 * a.u P (P \ H) := by
    refine (a.all_demand hh).trans ?_
    rw [a.pool hh,u,amt,amt,a.times,a.times,a.plus]
    refine a.less fun R hr => ?_
    by_cases e : R = P \ H
    · subst R; norm_num [b.size,disjoint_sdiff_self_right]
    by_cases d : Disjoint H R
    · have s := a.sdiff_alt hh hr d.symm
      have h := b.short (a.inside hr hb.sub.1 ⟨s,fun t => e (Subset.antisymm s t)⟩)
      simp [e,d]; exact_mod_cast h
    simp [e,d]
  have hc : (P.card:ℝ) - H.card = 4 := by
    rw [← Nat.cast_sub (card_le_card hh.sub.1),← card_sdiff_of_subset hh.sub.1,b.size]
    norm_num
  linarith only [ht,hc]

/-! ## An averaged lower bound from an eight-trace of greatest residual price -/

theorem weight_eights (hp : a.row a.J P) (hn : P.card = 12) (hz : a.z P < 17/4)
    (ht : a.row P S) (he : S.card = 8) :
    7 + a.eights P / 2 ≤ a.β P + a.z P := by
  let D := (a.rows P).filter fun H => H.card = 8
  obtain ⟨H,hH,hm⟩ := D.exists_max_image a.z
    ⟨S,mem_filter.mpr ⟨a.mem_rows.mpr ht,he⟩⟩
  obtain ⟨hh,he'⟩ := mem_filter.mp hH
  have hr := a.mem_rows.mp hh
  have h₁ : 7 + a.u P H ≤ a.β P + a.z P := by
    have h := (a.large_side hp.sub.1 (a.small hp) hr (by omega)).2
    linarith only [h,a.drop hr,a.beta_lower hr]
  by_cases hd : ∀ R ∈ D, R = H
  · have h₂ : a.eights P ≤ a.u P H := by
      exact a.inc fun R h h' => hd R (mem_filter.mpr ⟨a.mem_rows.mpr h,h'⟩)
    linarith only [h₁,h₂,a.un P H]
  push Not at hd
  obtain ⟨R,hR,hne⟩ := hd
  obtain ⟨hh',hr'⟩ := mem_filter.mp hR
  have hu := a.mem_rows.mp hh'
  have hz' : a.z P < 5 := by linarith only [hz]
  have hb := a.twelve_partner hp hz hn hr (by omega)
  have hs := a.contain_eight hz' hn hr he' hu hr' hne
  have hc : (P \ H).card = 4 := by rw [card_sdiff_of_subset hr.sub.1,he',hn]
  have hsub := a.inside hb hu.sub.1 (show P \ H ⊂ R from
    ⟨hs,fun h => by have := card_le_card h;omega⟩)
  have hd' := a.drop hsub
  have b : a.Square (P \ H) :=
    ⟨hb.sub.1.trans hp.sub.1,hc,by linarith only [hd',a.drop hu,hz]⟩
  linarith only [h₁,a.add_eights hz' hn hr he' hb,a.four_weight b,a.opposite_four hr hb b,
    a.split hr.sub.1,hm R hR,hd']

end Six

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

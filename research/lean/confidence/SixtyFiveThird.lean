import SixtyFiveHit

/-!
# The two-thirds bound on proper traces
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- At least nine labels and price below five suffice. Every proper trace
has size at most six, or a largest one supports a half measure. In the
second case an exterior point supplies the missing third. -/
theorem Family.third_bound (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f A)
    (hn : 9 ≤ A.card) (hz : left W w f T A < 5)
    (hp : RowAt f J P) (ha : A ⊆ J) (hd : Disjoint P A)
    {U : Finset V} (hu : ∀ v ∈ pool W f J P, A ⊆ omissions f J v → v ∈ U) :
    1 - mass w U ≤ 2 * (extra W w f J P - 1) := by
  by_contra! h
  by_cases he : ∃ B, RowAt f A B ∧ 7 ≤ B.card
  · obtain ⟨R,hR,hR'⟩ := he
    let D := A.powerset.filter (RowAt f A)
    have mem (C) (hc : RowAt f A C) : C ∈ D :=
      mem_filter.mpr ⟨mem_powerset.mpr hc.sub.1,hc⟩
    obtain ⟨B,hB,hm⟩ := D.exists_max_image card ⟨R,mem R hR⟩
    have hb := (mem_filter.mp hB).2
    have hl := hR'.trans (hm _ (mem R hR))
    have hz' : left W w f T B < 4 := by linarith only [hz,a.price_drop hb]
    have h₈ := (a.count_restriction hw hr hc ho B).trans
      (at_most_eight (a.remaining hb.ne) hz')
    have hsample := a.seven_or_eight ho (hs.sub hb.sub.1) hl h₈ hz'
    obtain ⟨j,hj,hj'⟩ := hb.some_out
    have hj₀ := a.missing_cost hp (ha hj) (fun t => disjoint_left.mp hd t hj)
    obtain ⟨v,hv,hv',hsub⟩ := hsample.capture_sum a hp (hb.sub.1.trans ha)
      (hd.mono_right hb.sub.1) (U:=U ∪ (pool W f J P ∩ f j))
      (by linarith only [a.union_mass U (pool W f J P ∩ f j),hj₀,h])
    have hvU : ¬A ⊆ omissions f J v := fun ht => hv' (mem_union_left _ (hu v hv ht))
    have hjv : j ∈ omissions f J v := mem_omissions.mpr
      ⟨ha hj,fun t => hv' (mem_union_right _ (mem_inter.mpr ⟨hv,t⟩))⟩
    have hsub' : B ⊂ A ∩ omissions f J v :=
      ⟨subset_inter hb.sub.1 hsub,fun ht => hj' (ht (mem_inter.mpr ⟨hj,hjv⟩))⟩
    have htrace := (hp.neighbor hv).1.tri_trace ha
      (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,hjv⟩⟩)
      (card_lt_card ⟨inter_subset_left,fun t => hvU (t.trans inter_subset_right)⟩)
    exact (card_lt_card hsub').not_ge (hm _ (mem _ htrace))
  have hb : (9:ℝ) ≤ A.card := by exact_mod_cast hn
  have h₁ := a.count_cap hp ha hd (le_refl (mass w U)) (c:=6) (by linarith only [hb])
    (by
      intro v hv hv'
      have h₆ : (A ∩ omissions f J v).card ≤ 6 := by
        by_contra! ht
        exact he ⟨_,(hp.neighbor hv).1.tri_trace ha (by omega)
          (card_lt_card ⟨inter_subset_left,fun t => hv' (hu v hv (t.trans inter_subset_right))⟩),ht⟩
      exact_mod_cast h₆)
  have hm : 0 ≤ 1-mass w U := by linarith only [h,a.gain hp]
  linarith only [h₁,h,mul_le_mul_of_nonneg_right hb hm]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

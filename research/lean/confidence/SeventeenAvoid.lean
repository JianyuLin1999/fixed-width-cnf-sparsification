import SeventeenChoice

/-!
# Large traces at a label outside a six-row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S A B : Finset I} {m : ℕ} {i j k l : I} {v₀ : V}

theorem SixChoice.avoid_large (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (hb : 3 ≤ A.card) :
    ((J \ Q).filter fun k => through W f Q A k).card ≤ 3 := by
  let L := (J \ Q).filter fun k => through W f Q A k
  have witness (k) (hk : k ∈ L) :
      ∃ R, RowAt f J R ∧ Q ∩ R = A ∧ ¬ R ⊆ Q ∧ k ∈ R := by
    obtain ⟨hk,v,hv,hv',hn⟩ := mem_filter.mp hk
    obtain ⟨hk,hkn⟩ := mem_sdiff.mp hk
    have hr := (mem_filter.mp hv).2
    have hvk := mem_omissions.mpr (show k ∈ J ∧ v ∉ f k from ⟨hk,hn⟩)
    refine ⟨omissions f J v,⟨⟨filter_subset _ _,?_⟩,⟨k,hvk⟩,v,rfl⟩,
      (omissions_inside a.row.sub.1 v).symm.trans hv',fun h => hkn (h hvk),hvk⟩
    obtain ⟨i,hi,hi'⟩ := hr.some_out
    exact fun hh => hi' (mem_omissions.mpr ⟨hi,(mem_omissions.mp (hh (a.row.sub.1 hi))).2⟩)
  change L.card ≤ 3
  rcases L.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h]; simp
  obtain ⟨R,hr,hr',hn,_⟩ := witness k hk
  have hs : L ⊆ R \ Q := by
    intro j hj
    obtain ⟨S,hs,hs',ht,hj'⟩ := witness j hj
    have heq := a.bad.unique_extension ho a.low a.row (show 3 ≤ A.card by omega)
      (ne_of_ssubset ha.sub) hs hr hs' hr' ht hn
    exact mem_sdiff.mpr ⟨heq ▸ hj',(mem_sdiff.mp (mem_filter.mp hj).1).2⟩
  refine (card_le_card hs).trans ?_
  rw [card_sdiff,hr']
  have := a.bound R hr
  omega

theorem SixChoice.reach (a : SixChoice W w f T J Q)
    (ho : ∀ i, Pure H W w T (f i)) (ha : RowAt f Q A) (hb : 3 ≤ A.card)
    (hk : k ∈ J \ Q) (hn : ¬ through W f Q A k) (hi : i ∈ A) :
    2 - extra W w f J Q ≤ mass w ((living W f A \ f k) \ f i) := by
  refine (a.through_all ho hk (ha.sub.1 hi)).trans (a.bad.fam.mono ?_)
  intro v hv
  obtain ⟨hv,hi'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1,
    ⟨⟨filter_subset _ _,?_⟩,⟨i,mem_omissions.mpr ⟨hi,hi'⟩⟩,v,rfl⟩⟩,hk'⟩,hi'⟩
  intro hs
  have hm : A ⊆ omissions f Q v := by
    rw [omissions_inside ha.sub.1] at hs
    exact hs.trans inter_subset_right
  by_cases he : omissions f Q v = A
  · exact hn ⟨v,hv,he,hk'⟩
  have hr := (mem_filter.mp hv).2
  have h₀ : RowAt f (omissions f Q v) A := by
    obtain ⟨u,hu⟩ := ha.witness
    exact ⟨⟨hm,fun ht => he (Subset.antisymm ht hm)⟩,ha.ne,u,by
      rw [omissions_inside hr.sub.1,hu,inter_eq_right.mpr hm]⟩
  have ht := a.bad.fam.three_strict ho (a.bad.separated.sub (ha.sub.1.trans a.row.sub.1)) hb
  linarith only [a.cheap,ht,a.bad.fam.price_drop h₀,a.bad.fam.price_drop hr]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

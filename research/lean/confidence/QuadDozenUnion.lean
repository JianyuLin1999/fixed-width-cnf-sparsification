import QuadDozenHit

/-!
# A twelve-row and any other large donor cover the seventeen points
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B N R S : Finset I} {i j k : I}

namespace QuadDozen

theorem eighthalf (a : Failure W w f T J 5) (hn : J.card = 33)
    (hp : RowAt f J P) (hr : RowAt f J R) (hne : P ≠ R) : (P ∩ R).card ≤ 8 := by
  have ht : 4 * (P ∩ R).card < J.card := by exact_mod_cast a.trace_quarter hp hr hne
  omega

theorem contained (hp : RowAt f J P) (hd : Disjoint Q P) : P ⊆ J \ Q :=
  fun _ hi => mem_sdiff.mpr ⟨hp.sub.1 hi,fun h => disjoint_left.mp hd h hi⟩

/-- If an exterior point is left, it lies in a third donor containing
the intersection. Three cyclic demands then cost too much. -/
theorem covers (a : Failure W w f T J 5)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33)
    (hz : left W w f T J < 6) (hq : RowAt f J Q) (he : Q.card = 16)
    (hx : extra W w f J Q < 3/2)
    (hp : RowAt f J P) (dp : Disjoint Q P) (ep : P.card = 12)
    (hl : left W w f T P < 9/2)
    (hr : RowAt f J R) (dr : Disjoint Q R) (er : 11 ≤ R.card)
    (hne : P ≠ R) : P ∪ R = J \ Q := by
  have hsub := union_subset (contained hp dp) (contained hr dr)
  refine Subset.antisymm hsub ?_
  intro i hi
  by_contra hi'
  have hs : 7 ≤ (P ∩ R).card := by
    have hlt := card_lt_card (show P ∪ R ⊂ J \ Q from ⟨hsub,fun h => hi' (h hi)⟩)
    rw [card_sdiff_of_subset hq.sub.1,hn,he] at hlt
    have := card_union_add_card_inter P R
    omega
  have ht := eighthalf a hn hp hr hne
  have htrace := hr.tri_trace hp.sub.1 (by omega) (by omega)
  have h₁ : left W w f T (P ∩ R) < 7/2 := by
    linarith only [a.fam.price_drop htrace,hl]
  obtain ⟨U,hu,_,hiu,hU⟩ := hit a.fam ho hq hx
    (inter_subset_left.trans (contained hp dp)) hs ht h₁
    (a.separated.sub (inter_subset_left.trans hp.sub.1)) hi
  have hip : i ∉ P := fun h => hi' (mem_union_left _ h)
  have hir : i ∉ R := fun h => hi' (mem_union_right _ h)
  have ht' := eighthalf a hn hr hu (fun h => hir (h.symm ▸ hiu))
  obtain ⟨j,hjp,hjr⟩ := not_subset.mp (show ¬ P ⊆ R from by
    intro h
    rw [inter_eq_left.mpr h] at ht
    omega)
  obtain ⟨k,hkr,hku⟩ := not_subset.mp (show ¬ R ⊆ U from by
    intro h
    rw [inter_eq_left.mpr h] at ht'
    omega)
  have hg := a.fam.cyclic_gain hu hp hr hiu hip hjp hjr hkr hku hU
    inter_subset_left inter_subset_right
  have ha := extra_add (W:=W) (w:=w) (f:=f) (show P ∩ R ⊆ J from
    inter_subset_left.trans hp.sub.1)
  have h₀ : left W w f T (P ∩ R) < 3 := by
    unfold left at hz ⊢
    linarith only [ha,hg,hz]
  have := a.fam.four_below_three h₀
  omega

end QuadDozen

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

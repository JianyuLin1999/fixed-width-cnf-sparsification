import Pruning

/-!
# Selecting many slots controlled by every live support at once
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

def Clean (S : Finset (Finset V)) (T : Finset V) (f : I → Finset V)
    (d : ℕ) (G : Finset I) :=
  ∀ U ∈ S, U ⊆ T → (touch G f U).card ≤ d ∧ ∀ i ∈ G, ¬ f i ⊆ U

def Works (S : Finset (Finset V)) (T : Finset V) (A : Finset I) (f : I → Finset V)
    (d r : ℕ) :=
  ∃ G ⊆ A, 2*r ≤ G.card ∧ Clean S T f d G

def escape (S : Finset (Finset V)) (T : Finset V) (A : Finset I) (f : I → Finset V)
    (d r : ℕ) (Q : Finset V) :=
  Q ⊆ T ∧ (r ≤ Q.card ∨ (outside A f (list S Q d)).card < 4*r)

theorem clean_of_short {S : Finset (Finset V)} {T Q : Finset V} {A : Finset I} {f : I → Finset V}
    (hp : (↑A : Set I).PairwiseDisjoint f)
    (hh : ∀ U ∈ S, U ⊆ T → (U \ Q).card < d) (hq : Q.card < r)
    (he : 4*r ≤ (outside A f (list S Q d)).card) : Works S T A f d r := by
  let G := outside A f (list S Q d) \ touch A f Q
  have hg : G ⊆ A := sdiff_subset.trans (filter_subset _ _)
  have hi (i) (h : i ∈ G) : Disjoint (f i) Q := by
    by_contra hx
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hg h,hx⟩)
  refine ⟨G,hg,?_,?_⟩
  · have h₁ := touch_card A f Q hp
    have h₂ : (outside A f (list S Q d)).card ≤ G.card + (touch A f Q).card := card_le_card_sdiff_add_card
    unfold G at h₂
    unfold G
    omega
  intro U hu ht
  constructor
  · have hs : touch G f U ⊆ touch A f (U \ Q) := by
      intro i h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp h₂
      exact mem_filter.mpr ⟨hg h₁,not_disjoint_iff.mpr
        ⟨v,hv,mem_sdiff.mpr ⟨hv',disjoint_left.mp (hi i h₁) hv⟩⟩⟩
    exact (card_le_card hs).trans ((touch_card A f _ hp).trans (hh _ hu ht).le)
  intro i h h'
  have h₁ := (mem_filter.mp (mem_sdiff.mp h).1).2
  apply h₁
  exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hu,hh _ hu ht⟩,mem_powerset.mpr
    (fun _ hv => mem_sdiff.mpr ⟨h' hv,disjoint_left.mp (hi i h) hv⟩)⟩

theorem escape_if_failure {S : Finset (Finset V)} {T : Finset V} {A : Finset I}
    {f : I → Finset V} (hd : 0 < d) (hp : (↑A : Set I).PairwiseDisjoint f)
    (h : ¬Works S T A f d r) :
    ∃ B ∈ S.powerset, d*B.card ≤ (area B).card ∧ escape S T A f d r (area B) := by
  obtain ⟨B,hb,ht,hc,hh⟩ := grow S T d hd
  refine ⟨B,mem_powerset.mpr hb,hc,ht,or_iff_not_imp_left.mpr fun hu => ?_⟩
  exact lt_of_not_ge fun he => h (clean_of_short hp hh (lt_of_not_ge hu) he)

end
end Robust.Explicit

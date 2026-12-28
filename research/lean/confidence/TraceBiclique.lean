import JointEdge

/-!
# A focused family excludes every biclique of unit weight on both shores
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

/-- The whole bundle is in every cover indexed by this set. -/
def buyers (f : I → Finset V) (J : Finset I) (A : Finset V) : Finset I :=
  J.filter fun i => A ⊆ f i

theorem Failure.few_buyers (a : Failure W w f T J m)
    (hs : A ⊆ living W f J) (ha : 1 ≤ mass w A) :
    2 * (buyers f J A).card < J.card := by
  rcases (buyers f J A).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,mul_zero]
    exact_mod_cast a.labels
  have hn : A ⊆ pool W f J (buyers f J A) := by
    intro v hv
    obtain ⟨hw,hc⟩ := living_mem (hs hv)
    exact mem_sdiff.mpr ⟨mem_core.mpr ⟨hw,fun _ hi => (mem_filter.mp hi).2 hv⟩,hc⟩
  have he : 1 ≤ extra W w f J (buyers f J A) := ha.trans (a.fam.mono hn)
  have ht : buyers f J A ⊆ J := filter_subset _ _
  simpa using a.prior (by decide : 0 < 1) ht h (by
    unfold left
    push_cast
    linarith only [extra_add (w:=w) (W:=W) (f:=f) ht,he])

theorem Failure.cross_bundles (a : Failure W w f T J m)
    (hs : A ⊆ living W f J) (ht : B ⊆ living W f J)
    (ha : 1 ≤ mass w A) (hb : 1 ≤ mass w B) :
    ∃ i ∈ J, ∃ x ∈ A, ∃ y ∈ B, x ∉ f i ∧ y ∉ f i := by
  by_contra h
  have hd : J ⊆ buyers f J A ∪ buyers f J B := by
    intro i hi
    by_cases hi' : A ⊆ f i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hi'⟩)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hi'
    exact mem_union_right _ (mem_filter.mpr ⟨hi,fun y hy =>
      by_contra fun h' => h ⟨i,hi,x,hx,y,hy,hx',h'⟩⟩)
  have := (card_le_card hd).trans (card_union_le _ _)
  have h₁ := a.few_buyers hs ha
  have h₂ := a.few_buyers ht hb
  omega

theorem Failure.no_biclique (a : Failure W w f T J m)
    (ho : ∀ i, Pure H W w T (f i))
    (hs : A ⊆ living W f J) (ht : B ⊆ living W f J)
    (he : ∀ x ∈ A, ∀ y ∈ B, ({x,y} : Finset V) ∈ H) (hb : 1 ≤ mass w B) :
    mass w A < 1 := by
  by_contra! ha
  obtain ⟨i,_,x,hx,y,hy,hx',hy'⟩ := a.cross_bundles hs ht ha hb
  obtain ⟨v,hv,hv'⟩ := touches.mp (ho i).2.2 _ (he x hx y hy)
  rcases mem_insert.mp hv with rfl|hv
  · exact hx' hv'
  exact hy' ((mem_singleton.mp hv) ▸ hv')

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

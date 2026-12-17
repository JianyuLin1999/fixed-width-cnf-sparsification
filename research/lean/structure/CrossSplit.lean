import CrossDefs

/-!
# Only minimal differences on crossing traces have to be paid for directly
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


def extra (H : Graph V) (X : Finset V) := (live H X).filter (Clash H)

theorem unavoidable (hx : Legal H X) (he : E ∈ H)
    (h : ¬∃ v ∈ E, E ∈ choices H X v) :
    ∃ S ∈ extra H X, S ⊆ E := by
  have hi (v) (hv : v ∈ E) : Legal H (insert v X) := by
    by_contra hn
    exact h ⟨v,hv,mem_filter.mpr ⟨he,hv,Or.inl hn⟩⟩
  obtain ⟨S,hs,hsE⟩ := (residual_cover hx).1 E he
  refine ⟨S,mem_filter.mpr ⟨hs,?_⟩,hsE⟩
  obtain ⟨⟨F,hf,hxF⟩,hne⟩ := lives hs
  have hS : S ⊆ E ∩ F := subset_inter hsE (hxF ▸ sdiff_subset)
  obtain ⟨v,hv⟩ := hne
  have h1 : 1 < S.card := by
    by_contra! hc
    have hc' := card_pos.mpr (show S.Nonempty from ⟨v,hv⟩)
    obtain ⟨u,hu⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have huE : u ∈ E := hsE (hu ▸ mem_singleton_self u)
    apply hi u huE F hf
    intro w hw
    by_cases hwX : w ∈ X
    · exact mem_insert_of_mem hwX
    have hm : w ∈ F \ X := mem_sdiff.mpr ⟨hw,hwX⟩
    rw [hxF,hu] at hm
    exact mem_insert.mpr (Or.inl (mem_singleton.mp hm))
  have hn : ¬ Legal H (X ∪ E.erase v) := fun hl =>
    h ⟨v,hsE hv,mem_filter.mpr ⟨he,hsE hv,Or.inr hl⟩⟩
  unfold Legal at hn
  push Not at hn
  obtain ⟨G,hg,hGe⟩ := hn
  have hnv : v ∉ G := by
    have hv' : v ∈ F \ X := hxF ▸ hv
    exact fun hm => notMem_erase _ _
      ((mem_union.mp (hGe hm)).resolve_left (mem_sdiff.mp hv').2)
  have hGe' : G ⊆ X ∪ E := hGe.trans (union_subset_union Subset.rfl (erase_subset ..))
  refine ⟨h1,E,he,F,hf,G,hg,hS,large_trace hx hi hg hGe',?_⟩
  rintro (h'|h')
  · exact hnv (mem_inter.mp (h' (hS hv))).2
  have hsub : G \ X ⊆ S := by
    rw [←hxF]
    intro w hw
    obtain ⟨hw,hwX⟩ := mem_sdiff.mp hw
    have hwE := (mem_union.mp (hGe' hw)).resolve_left hwX
    exact mem_sdiff.mpr ⟨(mem_inter.mp (h' (mem_inter.mpr ⟨hwE,hw⟩))).2,hwX⟩
  have hmem : G \ X ∈ tails H X := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨G,hg,rfl⟩,?_⟩
    obtain ⟨w,hw,hw'⟩ := not_subset.mp (hx G hg)
    exact ⟨w,mem_sdiff.mpr ⟨hw,hw'⟩⟩
  have hh := (mem_filter.mp hs).2 _ hmem hsub
  exact hnv (sdiff_subset (show v ∈ G \ X from hh ▸ hv))

theorem join (hb : Based H W) (hx : Legal H X) {J : V → Graph V}
    (hc : ∀ v ∈ W, Covers (J v) (choices H X v)) :
    Covers (extra H X ∪ W.biUnion J) H := by
  constructor
  · intro E he
    by_cases h : ∃ v ∈ E, E ∈ choices H X v
    · obtain ⟨v,hv,hm⟩ := h
      have hw := (hb E he).2 hv
      obtain ⟨S,hs,hl⟩ := (hc v hw).1 E hm
      exact ⟨S,mem_union_right _ (mem_biUnion.mpr ⟨v,hw,hs⟩),hl⟩
    obtain ⟨S,hs,hl⟩ := unavoidable hx he h
    exact ⟨S,mem_union_left _ hs,hl⟩
  · intro S hs
    rcases mem_union.mp hs with h | h
    · exact (residual_cover hx).2 S (mem_filter.mp h).1
    obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp h
    obtain ⟨hn,E,he,hsE⟩ := (hc v hv).2 S hv'
    exact ⟨hn,E,(mem_filter.mp he).1,hsE⟩

end
end Flagship.Containers.Routing.Cross

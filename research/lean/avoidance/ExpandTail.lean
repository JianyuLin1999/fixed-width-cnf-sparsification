import MarkedPrice
import FuturePieces

/-!
# Short forbidden sets at a legal prefix
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

/-- Every member of the target family is forbidden in the auxiliary downset.
There is no rank requirement on K. -/
def Guards (K : Graph V) (P : Finset V) (H : Graph V) : Prop :=
  ∀ X, Legal K (P ∪ X) → Legal H X

/-- The next target after moving X into the prefix. -/
def early (K H : Graph V) (W P : Finset V) (s : ℕ) : Graph V :=
  W.powerset.filter fun E =>
    E.Nonempty ∧ E.card ≤ s ∧ (∃ F ∈ H, E ⊆ F) ∧ ¬Legal K (P ∪ E)

theorem early_rank (K H : Graph V) (W P : Finset V) (s : ℕ) :
    ranked (early K H W P s) W s := by
  intro E he
  obtain ⟨hw,hn,hs,_⟩ := mem_filter.mp he
  exact ⟨hn,mem_powerset.mp hw,hs⟩

theorem early_guard (K H : Graph V) (W P : Finset V) (s : ℕ) :
    Guards K P (early K H W P s) :=
  fun _ hx _ he hu => (mem_filter.mp he).2.2.2.2 (hx.mono (union_subset_union_right hu))

theorem combine (hx : Legal H X) (hg : Covers A (early K H W P s)) :
    Covers (remain H (early K H W P s) X ∪ A) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hu⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨_,he,rfl⟩,sdiff_nonempty.mpr (hx _ he)⟩)
    by_cases hy : Legal (early K H W P s) F
    · exact ⟨F,mem_union_left _ (mem_filter.mpr ⟨hf,hy⟩),hu.trans sdiff_subset⟩
    obtain ⟨U,hU,hs⟩ : ∃ U ∈ early K H W P s, U ⊆ F := by simpa [Legal] using hy
    obtain ⟨T,ht,hh⟩ := hg.1 _ hU
    exact ⟨T,mem_union_right _ ht,hh.trans (hs.trans (hu.trans sdiff_subset))⟩
  · intro T hT
    rcases mem_union.mp hT with h|h
    · obtain ⟨⟨E,he,rfl⟩,hn⟩ := lives (mem_filter.mp h).1
      exact ⟨hn,_,he,sdiff_subset⟩
    obtain ⟨hn,S,hs,ht⟩ := hg.2 T h
    obtain ⟨E,he,hh⟩ := (mem_filter.mp hs).2.2.2.1
    exact ⟨hn,_,he,ht.trans hh⟩

theorem survives (hr : ranked H W k) (hx : Legal K (P ∪ X))
    (hf : F ∈ remain H (early K H W (P ∪ X) s) X)
    (hU : U ⊆ F) (hs : U.card ≤ s) : Legal K (P ∪ X ∪ U) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hf
  have h := hU.trans (active_size hr hm).1
  obtain ⟨E,he,hh⟩ := (lives hm).1
  by_cases hn : U.Nonempty
  · refine by_contra fun hy => hl U (mem_filter.mpr ⟨mem_powerset.mpr h,hn,hs,?_,hy⟩) hU
    exact ⟨_,he,hU.trans (hh.symm.subset.trans sdiff_subset)⟩
  · rwa [not_nonempty_iff_eq_empty.mp hn,union_empty]

theorem maximal (hr : ranked H W k) (hg : Guards K P H) (hx : Legal K (P ∪ X))
    (hf : F ∈ remain H (early K H W (P ∪ X) s) X) :
    ∃ U ⊆ F, s ≤ U.card ∧ Legal K (P ∪ (X ∪ U)) ∧
      (F \ U).Nonempty ∧ F \ U ⊆ blocked K W (P ∪ (X ∪ U)) := by
  have h := (mem_filter.mp hf).1
  have hn : ¬ Legal K (P ∪ (X ∪ F)) := fun h' => hazard Subset.rfl h (hg _ h')
  have hs : s ≤ F.card := by
    by_contra! hs
    exact hn (by rw [←union_assoc]; exact survives hr hx hf Subset.rfl hs.le)
  let A := F.powerset.filter fun U => Legal K (P ∪ (X ∪ U))
  obtain ⟨B,hb⟩ := powersetCard_nonempty.mpr hs
  obtain ⟨hb',he⟩ := mem_powersetCard.mp hb
  have hb₁ : B ∈ A := mem_filter.mpr ⟨mem_powerset.mpr hb',by
    rw [←union_assoc]; exact survives hr hx hf hb' he.le⟩
  obtain ⟨U,hu,hu'⟩ := exists_max_image A card ⟨B,hb₁⟩
  obtain ⟨hU,hv⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hU
  refine ⟨U,hus,he ▸ hu' B hb₁,hv,sdiff_nonempty.mpr ?_,?_⟩
  · intro h'
    exact hn (by rwa [Subset.antisymm h' hus])
  · intro v hv'
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv'
    refine mem_filter.mpr ⟨(active_size hr h).1 hv₁,?_⟩
    intro h'
    have h₂ := hu' (insert v U) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hv₁ hus),by rwa [union_insert,union_insert]⟩)
    rw [card_insert_of_notMem hv₂] at h₂
    omega

end
end Flagship.Containers.Routing.Expansion

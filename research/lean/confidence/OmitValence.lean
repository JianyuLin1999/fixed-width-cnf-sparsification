import OmitValenceLink
import OmitQuarter

/-!
# Ordinary degrees around vertices of weighted degree at least two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W D : Finset V} {w : V → ℝ} {T : ℝ} {m : ℕ}
variable {f : I → Finset V} {P J K : Finset I} {i : I}
variable {H : Graph V} {v₀ u : V}

/-- If each label in K omits at least one unit of D, it belongs to
the intersection of two distinct rows of D. A single pair can account
for strictly fewer than one quarter of all labels. -/
theorem Failure.pair_capacity (a : Failure W w f T J m) (hs : D ⊆ living W f J)
    (hk : K ⊆ J) (hd : ∀ i ∈ K, 1 ≤ mass w (D \ f i)) :
    K.card ≤ (D.image (omissions f J)).card.choose 2 * ((J.card-1)/4) := by
  let L := D.image (omissions f J)
  let g (E : Finset (Finset I)) := J.filter fun i => ∀ P ∈ E, i ∈ P
  have hrow {P : Finset I} (hP : P ∈ L) : RowAt f J P := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
    exact (mem_filter.mp (hs hx)).2
  have hp : K ⊆ (L.powersetCard 2).biUnion g := by
    intro i hi
    obtain ⟨P,hP,Q,hQ,hne⟩ := one_lt_card.mp
      (a.two_patterns (sdiff_subset.trans hs) (hd i hi))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hQ
    obtain ⟨hx,hxi⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hyi⟩ := mem_sdiff.mp hy
    refine mem_biUnion.mpr ⟨{omissions f J x,omissions f J y},mem_powersetCard.mpr
      ⟨insert_subset (mem_image_of_mem _ hx) (singleton_subset_iff.mpr
        (mem_image_of_mem _ hy)),card_pair hne⟩,mem_filter.mpr ⟨hk hi,?_⟩⟩
    intro P hP
    rcases mem_insert.mp hP with rfl|hP
    · exact mem_omissions.mpr ⟨hk hi,hxi⟩
    rw [mem_singleton.mp hP]
    exact mem_omissions.mpr ⟨hk hi,hyi⟩
  have he (E : Finset (Finset I)) (hE : E ∈ L.powersetCard 2) :
      (g E).card ≤ (J.card-1)/4 := by
    obtain ⟨hE,h₂⟩ := mem_powersetCard.mp hE
    obtain ⟨P,Q,hne,rfl⟩ := card_eq_two.mp h₂
    have ha := a.trace_quarter (hrow (hE (mem_insert_self _ _)))
      (hrow (hE (mem_insert_of_mem (mem_singleton_self _)))) hne
    have hb : 4*(P ∩ Q).card < J.card := by exact_mod_cast ha
    have hh : g {P,Q} ⊆ P ∩ Q := by
      intro i hi
      have ht := (mem_filter.mp hi).2
      exact mem_inter.mpr ⟨ht P (by simp),ht Q (by simp)⟩
    exact (card_le_card hh).trans (by omega)
  simpa only [card_powersetCard,L] using
    (card_le_card hp).trans (card_biUnion_le_card_mul _ _ _ he)

theorem Failure.self_high (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J)
    (hg : 2 ≤ deg H (living W f J) w v₀) :
    4 ≤ (adj H (living W f J) v₀).card := by
  by_contra! hn
  have hq : 4*(omissions f J v₀).card < J.card := by
    exact_mod_cast a.quarter_of_two (mem_filter.mp hv).2 (hg.trans (row_degree_le ho hw hv))
  have h := a.pair_capacity (adj_sub H _ v₀) (show J \ omissions f J v₀ ⊆ J from sdiff_subset)
    (by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact omitted_neighbors_unit hw hr hc ho hv hi (by
        by_contra hh
        exact hn (mem_omissions.mpr ⟨hi,hh⟩)))
  have ht := h.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2
    (card_image_le.trans (show (adj H (living W f J) v₀).card ≤ 3 by omega))))
  rw [card_sdiff_of_subset (mem_filter.mp hv).2.sub.1,
    show Nat.choose 3 2 = 3 by decide] at ht
  omega

theorem Failure.near_high (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J) (hu : u ∈ living W f J)
    (he : ({v₀,u} : Finset V) ∈ H) (hg : 2 ≤ deg H (living W f J) w v₀) :
    4 ≤ (adj H (living W f J) u).card := by
  by_contra! hn
  have hq : 4*(omissions f J v₀).card < J.card := by
    exact_mod_cast a.quarter_of_two (mem_filter.mp hv).2 (hg.trans (row_degree_le ho hw hv))
  have hh : 2*(omissions f J u).card < J.card := by
    exact_mod_cast a.row_half (mem_filter.mp hu).2
  let D := (adj H (living W f J) u).erase v₀
  have hd : D.card ≤ 2 := by
    have hm : v₀ ∈ adj H (living W f J) u := adj_mem.mpr ⟨hv,by rwa [pair_comm]⟩
    rw [show D = _ from rfl,card_erase_of_mem hm]
    omega
  let P := omissions f J v₀ ∪ omissions f J u
  have h := a.pair_capacity (show D ⊆ living W f J from
    (erase_subset _ _).trans (adj_sub _ _ _)) (show J \ P ⊆ J from sdiff_subset)
    (by
      intro i hi
      obtain ⟨hi,hP⟩ := mem_sdiff.mp hi
      obtain ⟨hvi,hui⟩ := not_or.mp (mt mem_union.mpr hP)
      have hu' : u ∈ f i := by
        by_contra hh'
        exact hui (mem_omissions.mpr ⟨hi,hh'⟩)
      refine (omitted_neighbors_unit hw hr hc ho hu hi hu').trans (a.fam.mono ?_)
      intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,hy⟩,hn⟩
      intro heq
      exact hvi (mem_omissions.mpr ⟨hi,fun hm => hn (heq.symm ▸ hm)⟩))
  have ht := h.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (card_image_le.trans hd)))
  have hs : P ⊆ J := union_subset (mem_filter.mp hv).2.sub.1 (mem_filter.mp hu).2.sub.1
  rw [card_sdiff_of_subset hs,show Nat.choose 2 2 = 1 by decide,one_mul] at ht
  have hb : P.card ≤ (omissions f J v₀).card + (omissions f J u).card := card_union_le _ _
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import ActiveResidual

/-!
# A maximal legal part and a simultaneous release of every outstanding vertex
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


structure Swap (H : Graph V) (W X F C : Finset V) (s k : ℕ) : Prop where
  apart : Disjoint X F
  small : F.card ≤ k
  safe : safe H X F s
  part : C ⊆ F
  room : s ≤ C.card
  legal : Legal H (X ∪ C)
  left : (F \ C).Nonempty
  out : F \ C ⊆ blocked H W (X ∪ C)

theorem exists_swap (hx : Legal H X) (ha : A ⊆ H) (hr : ranked A W k)
    (hf : F ∈ delayed H A X s) : ∃ C, Swap H W X F C s k := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hf
  obtain ⟨hw,hk⟩ := active_size hr hm
  let L := F.powerset.filter fun B => Legal H (X ∪ B)
  have hin (C : Finset V) : C ∈ L ↔ C ⊆ F ∧ Legal H (X ∪ C) := by
    simp [L]
  obtain ⟨C,hc,ht⟩ := exists_max_image L card ⟨∅,(hin _).mpr ⟨empty_subset _,by simpa⟩⟩
  obtain ⟨hu,hl⟩ := (hin _).mp hc
  have he : ¬ F ⊆ C := fun h => hazard ha hm (hl.mono (union_subset_union_right h))
  have hh : s < F.card := lt_of_not_ge fun h => hazard ha hm (hs F Subset.rfl h)
  obtain ⟨P,hp⟩ := powersetCard_nonempty.mpr hh.le
  obtain ⟨hp₁,hp₂⟩ := mem_powersetCard.mp hp
  refine ⟨C,apart hm,hk,hs,hu,hp₂ ▸ ht P ((hin _).mpr ⟨hp₁,hs P hp₁ hp₂.le⟩),
    hl,sdiff_nonempty.mpr he,?_⟩
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
  refine mem_filter.mpr ⟨hw hv₁,fun h => ?_⟩
  have hc' := ht (insert v C) ((hin _).mpr ⟨insert_subset hv₁ hu, by rwa [union_insert]⟩)
  rw [card_insert_of_notMem hv₂] at hc'
  omega

def freed (H : Graph V) (W Y P : Finset V) :=
  blocked H W Y \ blocked H W (Y \ P)

theorem Swap.less (hc : Swap H W X F C s k) : C.card < k := by
  have hu := card_pos.mpr hc.left
  rw [card_sdiff_of_subset hc.part] at hu
  exact lt_of_lt_of_le (by omega : C.card < F.card) hc.small

theorem Swap.partial (hc : Swap H W X F C s k) (hp : P ⊆ C) :
    X ⊆ (X ∪ C) \ P := by
  intro v hv
  exact mem_sdiff.mpr ⟨mem_union_left _ hv,
    fun h => disjoint_left.mp hc.apart hv (hc.part (hp h))⟩

theorem Swap.released (hc : Swap H W X F C s k) (hp : P ⊆ C) (hu : P.card = k-s) :
    F \ C ⊆ freed H W (X ∪ C) P := by
  intro v hv
  refine mem_sdiff.mpr ⟨hc.out hv, fun h => (mem_filter.mp h).2 ?_⟩
  have hd := disjoint_of_subset_right (hp.trans hc.part) hc.apart
  rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint hd,←union_insert]
  apply hc.safe _ (insert_subset (mem_sdiff.mp hv).1 (sdiff_subset.trans hc.part))
  refine (card_insert_le _ _).trans ?_
  rw [card_sdiff_of_subset hp]
  have h₁ := hc.room
  have h₂ := hc.less
  have h₃ := card_le_card hp
  omega

theorem Swap.many (hc : Swap H W X F C s k) (hv : v ∈ F \ C)
    (he : E ∈ H) (hy : E ⊆ insert v (X ∪ C)) : s ≤ (C ∩ E).card := by
  by_contra! h
  have hl := hc.safe (insert v (C ∩ E))
    (insert_subset (mem_sdiff.mp hv).1 (inter_subset_left.trans hc.part))
    ((card_insert_le _ _).trans h)
  apply hl E he
  intro z hz
  rcases mem_insert.mp (hy hz) with rfl | h'
  · exact mem_union_right _ (mem_insert_self _ _)
  rcases mem_union.mp h' with hx | hc'
  · exact mem_union_left _ hx
  exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hc',hz⟩))

end
end Flagship.Containers.Routing

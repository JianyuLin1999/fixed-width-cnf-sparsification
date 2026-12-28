import SeventeenSevenTip

/-!
# The weight on each side of a split
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven
namespace SevenModel
variable {g : Fin 7 → I} {k : I} {i j : Fin 6} {U : Finset V}

def fibre (W : Finset V) (f : I → Finset V) (Q : Finset I) (g : Fin 7 → I) (i : Fin 6) :=
  (living W f Q).filter fun v => omissions f Q v = (side i).image g

theorem unique_side (b : SevenModel f Q g) (he : (side i).image g = (side j).image g) : i = j := by
  by_contra h
  refine Seven.halves i j h ?_
  ext l
  rw [←b.image_mem (side i) l,←b.image_mem (side j) l,he]

theorem fibre_disjoint (b : SevenModel f Q g) (hn : i ≠ j) :
    Disjoint (fibre W f Q g i) (fibre W f Q g j) :=
  disjoint_left.mpr fun _ h h' => hn (b.unique_side
    ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2))

theorem fibre_pay (b : SevenModel f Q g) (a : Seven W w f T Q)
    (ho : ∀ i, Pure H W w T (f i)) (i : Fin 6)
    (hu : 1 ≤ mass w ((pool W f Q ((side (Seven.opposite i)).image g) ∩ U) \
      f (g (Classical.choose (side_tip i))))) :
    4 ≤ left W w f T Q + mass w (fibre W f Q g i ∩ U) := by
  let x := Classical.choose (side_tip i)
  have hx : x ∈ tip ∧ x ∈ side i := Classical.choose_spec (side_tip i)
  have hs : (pool W f Q ((side (Seven.opposite i)).image g) ∩ U) \ f (g x) ⊆
      (fibre W f Q g i ∩ U) ∪ tiny W f Q (g x) := by
    intro v hv
    obtain ⟨hv,hx'⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hU⟩ := mem_inter.mp hv
    obtain ⟨hr,hd⟩ := (b.rows _).neighbor hv
    have hl : v ∈ living W f Q := mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,hr⟩
    by_cases h : (omissions f Q v).card ≤ 2
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,h,mem_omissions.mpr ⟨b.mem _,hx'⟩⟩)
    have ht := b.side_donor i hr hd
    have he : omissions f Q v = (side i).image g := by
      by_contra hn
      have hm := a.meet hr (b.rows _) hn
      rw [show omissions f Q v ∩ (side i).image g = omissions f Q v from
        Subset.antisymm inter_subset_left (subset_inter Subset.rfl ht)] at hm
      exact h hm
    exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hl,he⟩,hU⟩)
  have h₁ := hu.trans (a.fam.mono hs)
  have hj := b.tip_price a ho hx.1
  have hz : mass w ((fibre W f Q g i ∩ U) ∩ tiny W f Q (g x)) ≥ 0 :=
    sum_nonneg fun v _ => a.fam.pos v
  have h₂ : mass w ((fibre W f Q g i ∩ U) ∪ tiny W f Q (g x)) +
      mass w ((fibre W f Q g i ∩ U) ∩ tiny W f Q (g x)) =
      mass w (fibre W f Q g i ∩ U) + mass w (tiny W f Q (g x)) := sum_union_inter
  linarith only [hj,h₁,h₂,hz]

theorem fibre_price (b : SevenModel f Q g) (a : Seven W w f T Q)
    (ho : ∀ i, Pure H W w T (f i)) (i : Fin 6) :
    4 ≤ left W w f T Q + mass w (fibre W f Q g i) := by
  let A := (side (Seven.opposite i)).image g
  have hh := b.side_out i (Classical.choose_spec (side_tip i)).2
  have hv : 1 ≤ mass w ((pool W f Q A ∩ pool W f Q A) \
      f (g (Classical.choose (side_tip i)))) := by
    rw [inter_self,pool_charge (mem_sdiff.mp hh).1]
    exact a.fam.charge (b.rows _) (mem_sdiff.mp hh).1 (mem_sdiff.mp hh).2
  exact (b.fibre_pay a ho i hv).trans (add_le_add le_rfl (a.fam.mono inter_subset_left))

theorem fibre_blocked (b : SevenModel f Q g) (a : Seven W w f T Q)
    (ho : ∀ i, Pure H W w T (f i)) (i : Fin 6)
    (ht : through W f Q ((side (Seven.opposite i)).image g) k) :
    4 ≤ left W w f T Q + mass w (fibre W f Q g i ∩ f k) :=
  b.fibre_pay a ho i (a.fam.blocked ht
    (b.side_out i (Classical.choose_spec (side_tip i)).2))

end SevenModel

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

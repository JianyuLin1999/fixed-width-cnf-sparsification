import KeepObstruction

/-!
# A smallest obstruction has a repair of size two
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem repair_two (hz : ¬Legal H Z) (hs : R ⊆ spare H Z)
    (hc : R.card = 2) (hy : Legal H (Z \ R)) : R ∈ repairs H Z := by
  obtain ⟨S,ht,hu⟩ := Transversal.existence ((residual_iff hs).mpr hy) hs
  have he := eq_of_subset_of_card_le hu (hc.le.trans (at_least_two hz ht))
  exact he ▸ (show S ∈ repairs H Z from ht)

theorem minimal_bad (hb : bad H Z) (hm : ∀ v ∈ spare H Z, ¬bad H (Z.erase v)) :
    ∃ R ∈ repairs H Z, R.card = 2 := by
  obtain ⟨x,hx⟩ := hb.1
  have hz := (mem_filter.mp hx).2.1
  have ht : ¬Z ⊆ core H Z := fun h => hz (legal_sub hb.2 h)
  obtain ⟨v,hv⟩ := sdiff_nonempty.mpr ht
  obtain ⟨u,hu,hn,hy⟩ := new_vertex hb hv (hm v hv)
  have hc : ({u,v} : Finset V).card = 2 := by simp [hn]
  refine ⟨{u,v},repair_two hz (insert_subset hu (singleton_subset_iff.mpr hv)) hc ?_,hc⟩
  apply legal_sub hy
  intro w hw
  obtain ⟨hw,h⟩ := mem_sdiff.mp hw
  simp only [mem_insert,mem_singleton,not_or] at h
  exact mem_erase.mpr ⟨h.1,mem_erase.mpr ⟨h.2,hw⟩⟩

theorem witness (hr : ¬regular H W) :
    ∃ Z ⊆ W, (core H Z).Nonempty ∧ ∃ R ∈ repairs H Z, R.card = 2 := by
  unfold regular at hr
  push Not at hr
  obtain ⟨U,hu,hh⟩ := hr
  obtain ⟨Z,hz,hm⟩ := exists_min_image (W.powerset.filter (bad H)) card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu,hh⟩⟩
  obtain ⟨hz,hb⟩ := mem_filter.mp hz
  have hs := mem_powerset.mp hz
  refine ⟨Z,hs,hb.1,minimal_bad hb fun v hv he => ?_⟩
  have h := hm (Z.erase v)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v Z).trans hs),he⟩)
  exact h.not_gt (card_erase_lt_of_mem (mem_sdiff.mp hv).1)

end
end Flagship.Containers.Routing.Persistence

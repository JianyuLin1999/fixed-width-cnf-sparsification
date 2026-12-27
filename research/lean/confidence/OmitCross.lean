import OmitBill

/-!
# A choice between singleton and pair tests at the boundary

A vertex omitted by the reference cover has no neighbor omitted by
the same cover. Thus, outside the chosen set, each omitted vertex
can pay independently for its singleton or for its incident pairs.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W A : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i : I}

theorem cross_charge (H : Graph V) (w : V → ℝ) (A D : Finset V) :
    let P := D.filter fun u => deg H A w u ≤ 1
    (∑ u ∈ D, w u * min 1 (deg H A w u)) =
      mass w D - mass w P + links H w P A := by
  intro P
  unfold P mass links crossCost
  rw [sum_filter,sum_filter,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : deg H A w u ≤ 1
  · rw [if_pos h,if_pos h,min_eq_right h]
    ring
  rw [if_neg h,if_neg h,min_eq_left (le_of_not_ge h)]
  ring

theorem cross_bill (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (ha : A ⊆ living W f J) :
    2 * (mass w (A ∩ f i) - mass w (A \ f i)) ≤
      links H w (A ∩ f i) (A ∩ f i) +
        2 * ∑ u ∈ (living W f J \ A) \ f i, w u * min 1 (deg H A w u) := by
  let D := (living W f J \ A) \ f i
  let P := D.filter fun u => deg H A w u ≤ 1
  have hp : P ⊆ D := filter_subset _ _
  have hu : D ⊆ living W f J := sdiff_subset.trans sdiff_subset
  have hn : ∀ u ∈ P, u ∉ f i := fun u h => (mem_sdiff.mp (hp h)).2
  have hd : Disjoint P (A ∩ f i) :=
    disjoint_left.mpr fun u h h' => hn u h (mem_inter.mp h').2
  have hz : links H w P P = 0 := by
    apply links_vanish
    intro a ha b hb he
    obtain ⟨c,hc,hf⟩ := touches.mp (ho i).2.2 _ he
    rcases mem_insert.mp hc with rfl|h
    · exact hn _ ha hf
    exact hn _ hb ((mem_singleton.mp h) ▸ hf)
  have hm : mass w (living W f J \ f i) = mass w (A \ f i) + mass w D := by
    have he : A \ f i ⊆ living W f J \ f i := sdiff_subset_sdiff_left _ ha
    have hd' : (living W f J \ f i) \ (A \ f i) = D := by
      ext a
      simp only [D,mem_sdiff]
      tauto
    unfold mass
    rw [←hd',sum_sdiff_eq_sub he]
    ring
  have hs : P ∪ (A ∩ f i) ⊆ living W f J :=
    union_subset (hp.trans hu) (inter_subset_left.trans ha)
  have hh := mixed_bill hw hr hc ho hi hs
  have hb : mass w (P ∪ (A ∩ f i)) = mass w P + mass w (A ∩ f i) := sum_union hd
  rw [links_union hd,hz,hm,hb] at hh
  rw [cross_charge H w A D]
  have hl : links H w P (A ∩ f i) ≤ links H w P A :=
    links_mono hw H Subset.rfl inter_subset_left
  linarith only [hh,hl]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

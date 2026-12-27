import OmitCross
import RateDesignResidual

/-!
# The exact test cost after fixing the set of singleton purchases

Twice the cost of the remaining edges is their ordered weight. This
gives a test for optimality of a proposed singleton purchase C, in
terms of all possible sets S of unbought vertices.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {W A C D P : Finset V} {H : Graph V} {w : V → ℝ}

theorem anchor_links_iff (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hf : Loopless H)
    (hs : C ⊆ W) :
    Costly H w (mass w C) ↔
      ∀ S ⊆ W, 2 * (mass w S - mass w (W \ C)) ≤ links H w S S := by
  have hm : mass w (W \ C) + mass w C = mass w W := sum_sdiff hs
  constructor
  · intro hc S hS
    have hh : Hits (induced H S) (outside H (W \ S)) := by
      refine ⟨?_,fun E he => (induced_rank hr S E he).1⟩
      intro E he
      obtain ⟨he,hd⟩ := mem_filter.mp he
      refine ⟨E,mem_filter.mpr ⟨he,?_⟩,Subset.rfl⟩
      intro v hv
      by_contra hn
      exact disjoint_left.mp hd hv (mem_sdiff.mpr ⟨(hr E he).2.1 hv,hn⟩)
    have hb : mass w C - mass w (W \ S) ≤ Fragments.price w (induced H S) :=
      outside_budget hw hc _ _ hh
    have hp : links H w S S = 2 * Fragments.price w (induced H S) := by
      rw [(induced_agrees H S).links_eq Subset.rfl Subset.rfl]
      exact cross_total (induced_rank hr S) (fun v he => hf v (mem_filter.mp he).1) w
    have he : mass w (W \ S) + mass w S = mass w W := sum_sdiff hS
    linarith only [hb,hp,he,hm]
  intro h G hg
  let B := sites G W
  have hh := h (W \ B) sdiff_subset
  have he : mass w (W \ B) + mass w B = mass w W := sum_sdiff (sites_in _ _)
  have hb : mass w B + links H w (W \ B) (W \ B) / 2 ≤ Fragments.price w G :=
    Design.lower_by_links hr hf hw hg
  linarith only [hh,he,hb,hm]

theorem anchor_split (ho : Hits (singles C) H) (ha : A ⊆ C) (hp : P ⊆ W \ C) :
    2 * (mass w (P ∪ A) - mass w (W \ C)) ≤ links H w (P ∪ A) (P ∪ A) ↔
      2 * mass w A ≤ links H w A A +
        2 * (mass w (W \ C) - mass w P + links H w P A) := by
  have hn : ∀ u ∈ P, u ∉ C := fun _ h => (mem_sdiff.mp (hp h)).2
  have hd : Disjoint P A := disjoint_left.mpr fun _ h h' => hn _ h (ha h')
  have hz : links H w P P = 0 := by
    apply links_vanish
    intro a ha b hb he
    obtain ⟨c,hc,hf⟩ := touches.mp ho _ he
    rcases mem_insert.mp hc with rfl|h
    · exact hn _ ha hf
    exact hn _ hb ((mem_singleton.mp h) ▸ hf)
  have hu : mass w (P ∪ A) = mass w P + mass w A := sum_union hd
  rw [links_union hd,hz,hu]
  constructor <;> intro h <;> linarith only [h]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

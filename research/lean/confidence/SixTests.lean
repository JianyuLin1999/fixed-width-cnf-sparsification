import SixSharp
import RateDesignResidual

/-!
# Testing the cost by choosing a set of vertices

Once the purchased vertices are fixed, the cheapest completion buys
every edge disjoint from them. This also covers singleton edges.
-/

namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real Filter Topology
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {W : Finset V} {H : Finset (Finset V)}
  {w : V → ℝ} {T : ℝ}

theorem direct_test_iff (hr : ranked H W 2) (hw : ∀ v, 0 < w v) :
    Costly H w T ↔ ∀ U ⊆ W,
      T ≤ (∑ v ∈ U, w v) + ∑ E ∈ H with E ⊆ W \ U, ∏ v ∈ E, w v := by
  constructor
  · intro hc U _
    have he : Hits (induced H (W \ U)) (outside H U) := by
      constructor
      · intro E he
        obtain ⟨h,d⟩ := mem_filter.mp he
        exact ⟨E,mem_filter.mpr ⟨h,fun v hv =>
          mem_sdiff.mpr ⟨(hr E h).2.1 hv,disjoint_left.mp d hv⟩⟩,Subset.rfl⟩
      · exact fun E he => (hr E (mem_filter.mp he).1).1
    have hb := outside_budget hw hc U _ he
    exact (sub_le_iff_le_add'.mp hb)
  · intro h G hg
    let U := sites G W
    have hl := h U (sites_in G W)
    have hp : Fragments.price w (induced H (W \ U)) ≤ Fragments.price w (G \ singles U) :=
      sum_le_sum_of_subset_of_nonneg (Dyad.Exact.Edit.Design.remaining_pairs hr hg)
        (fun _ _ _ => prod_nonneg fun v _ => (hw v).le)
    have eq : Fragments.price w (G \ singles U) + Fragments.price w (singles U) =
        Fragments.price w G := sum_sdiff (sites_sub G W)
    rw [sites_price,add_comm] at eq
    exact hl.trans ((add_le_add (le_refl _) hp).trans_eq eq)

/-- The residual cost bound stated with finite sums and positivity only on the ground set. -/
theorem plain_six (hr : ∀ E ∈ H, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ 2)
    (hw : ∀ v ∈ W, 0 < w v)
    (hc : ∀ U ⊆ W, T ≤ (∑ v ∈ U, w v) + ∑ E ∈ H with E ⊆ W \ U, ∏ v ∈ E, w v)
    (C : Finset (Finset V))
    (ho : ∀ B ∈ C, B ⊆ W ∧ (∑ v ∈ B, w v) = T ∧ (∀ E ∈ H, ∃ v ∈ E, v ∈ B))
    (hn : 33 ≤ C.card) : 6 ≤ T - ∑ v ∈ W with (∀ B ∈ C, v ∈ B), w v := by
  let p := fun v => if v ∈ W then w v else (1:ℝ)
  have hp : ∀ v, 0 < p v := by
    intro v
    dsimp [p]
    split
    · exact hw v ‹_›
    · exact one_pos
  have agree : ∀ A ⊆ W, (∑ v ∈ A, p v) = ∑ v ∈ A, w v :=
    fun A ha => sum_congr rfl fun v hv => if_pos (ha hv)
  have h : Costly H p T := by
    apply (direct_test_iff hr hp).mpr
    intro U hu
    refine (hc U hu).trans_eq (congrArg₂ (· + ·) (agree U hu).symm ?_)
    exact sum_congr rfl fun E he => prod_congr rfl fun v hv =>
      (if_pos ((hr E (mem_filter.mp he).1).2.1 hv)).symm
  rw [← agree _ (filter_subset _ W)]
  exact Split.cover_family_six hp hr h C (fun B hb =>
    ⟨(ho B hb).1,(agree _ (ho B hb).1).trans (ho B hb).2.1,(ho B hb).2.2⟩) hn

end
end Flagship.Containers.Routing.Precision.Spectrum

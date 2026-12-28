import TraceEmpty

/-!
# Two neighbors per test and three changes on each side of an exchange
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

theorem trace_shore (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hj : j ∈ J) (hv : v₀ ∈ f i \ f j) :
    1 ≤ mass w (adj H (f j \ f i) v₀) := by
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  refine (omitted_neighbors_unit hw hr hc ho (trace_lives ho hi hj hv hn) hi hv).trans
    (vol_mono hw ?_)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  have he := (adj_mem.mp hy).2
  refine adj_mem.mpr ⟨mem_sdiff.mpr ⟨?_,hy'⟩,he⟩
  obtain ⟨x,hx,hx'⟩ := touches.mp (ho j).2.2 _ he
  rcases mem_insert.mp hx with rfl|hx
  · exact False.elim (hn hx')
  exact (mem_singleton.mp hx) ▸ hx'

theorem trace_sub (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hj : j ∈ J) : f i \ f j ⊆ living W f J :=
  fun _ h => trace_lives ho hi hj (mem_sdiff.mp h).1 (mem_sdiff.mp h).2

theorem Failure.trace_light (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ living W f J) : w v₀ < 1 := by
  obtain ⟨i,hi,hh⟩ := (mem_filter.mp hv).2.some_out
  have hu : v₀ ∈ f i := by_contra fun ht => hh (mem_omissions.mpr ⟨hi,ht⟩)
  have hd := omitted_neighbors_unit hw hr hc ho hv hi hu
  have h := a.no_biclique ho (singleton_subset_iff.mpr hv)
    (sdiff_subset.trans (adj_sub H _ _)) (fun x hx y hy => by
      rw [mem_singleton.mp hx]
      exact (adj_mem.mp (mem_sdiff.mp hy).1).2) hd
  simpa [mass] using h

theorem Failure.trace_two (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : S ⊆ living W f J) (hm : 1 ≤ mass w S) :
    2 ≤ S.card := by
  by_contra! hh
  rcases S.eq_empty_or_nonempty with he|he
  · norm_num [he,mass] at hm
  obtain ⟨x,hx⟩ := he
  have ht : S = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
    (by rw [card_singleton];omega)).symm
  have hw' := a.trace_light hw hr hc ho (hs hx)
  exact hw'.not_ge (by simpa [ht,mass] using hm)

theorem Failure.trace_three (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (hn : i ≠ j) :
    3 ≤ (f i \ f j).card := by
  by_contra! hh
  have hs := trace_sub ho hi hj
  have ht := trace_sub ho hj hi
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ f i ⊆ f j from
    fun h => hn (trace_pair ho h hw a.fam.inj).symm)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp (show ¬ f j ⊆ f i from
    fun h => hn (trace_pair ho h hw a.fam.inj))
  have ha := (trace_shore hw hr hc ho hi hj (mem_sdiff.mpr ⟨hx,hx'⟩)).trans
    (vol_mono hw (adj_sub H _ _))
  have hb := (trace_shore hw hr hc ho hj hi (mem_sdiff.mpr ⟨hy,hy'⟩)).trans
    (vol_mono hw (adj_sub H _ _))
  refine ha.not_gt (a.no_biclique ho ht hs ?_ hb)
  intro u hu v hv
  have hd := a.trace_two hw hr hc ho ((adj_sub H _ u).trans hs)
    (trace_shore hw hr hc ho hj hi hu)
  have he := eq_of_subset_of_card_le (adj_sub H _ u) (show
    (f i \ f j).card ≤ (adj H (f i \ f j) u).card by omega)
  exact (adj_mem.mp (he.symm.subset hv)).2

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

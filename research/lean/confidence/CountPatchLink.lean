import SplitActive
import SplitMatch
import RepairPlan

/-!
# Actual graph neighbors in the pool of a row
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {H : Graph V} {v₀ u : V}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- Every neighbor of a point omitted precisely on P belongs to
every cover indexed by P. This also excludes a loop at that point. -/
theorem RowAt.bloc_isolated (p : RowAt f J P) (ho : ∀ i, Pure H W w T (f i))
    (hv : v₀ ∈ bloc W f J P) (hu : u ∈ W \ core W f P) :
    ({v₀,u} : Finset V) ∉ H := by
  intro he
  apply (mem_sdiff.mp hu).2
  refine mem_core.mpr ⟨(mem_sdiff.mp hu).1,?_⟩
  intro i hi
  have hvi : v₀ ∉ f i := (mem_omissions.mp (show i ∈ omissions f J v₀ by
    rw [(mem_filter.mp hv).2]; exact hi)).2
  have hits (j : I) (_ : j ∈ J) : ∃ a ∈ ({v₀,u} : Finset V), a ∈ f j :=
    touches.mp (ho j).2.2 _ he
  obtain ⟨a,ha,hai⟩ := hits i (p.sub.1 hi)
  rcases mem_insert.mp ha with rfl|ha
  · exact False.elim (hvi hai)
  rwa [mem_singleton.mp ha] at hai

theorem RowAt.bloc_mem (p : RowAt f J P) (ho : ∀ i, Pure H W w T (f i)) :
    (bloc W f J P).Nonempty := by
  obtain ⟨v,he⟩ := p.witness
  obtain ⟨i,hi,hn⟩ := p.some_out
  have hv : v ∈ f i := by
    by_contra h
    exact hn (he ▸ mem_omissions.mpr ⟨hi,h⟩)
  exact ⟨v,mem_filter.mpr ⟨(ho i).1 hv,he⟩⟩

/-- Purchase the actual neighbors in the pool as a test cover of the
exclusive link of v. No maximality of the displayed family is used. -/
theorem RowAt.bloc_degree (p : RowAt f J P) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hv : v₀ ∈ bloc W f J P) :
    1 ≤ deg H (pool W f J P) w v₀ := by
  obtain ⟨i,hi,hn⟩ := p.some_out
  obtain ⟨j,hj⟩ := p.ne
  have hrow := (mem_filter.mp hv).2
  have hvi : v₀ ∈ f i := by
    by_contra h
    exact hn (hrow ▸ mem_omissions.mpr ⟨hi,h⟩)
  have hvj : v₀ ∉ f j := (mem_omissions.mp (show j ∈ omissions f J v₀ by
    rw [hrow];exact hj)).2
  have ha : Hits (singles (adj H (pool W f J P) v₀)) (branch H (f i) v₀) := by
    apply touches.mpr
    intro G hg
    obtain ⟨E,he,rfl⟩ := mem_image.mp hg
    obtain ⟨he,he'⟩ := mem_filter.mp he
    have hve : v₀ ∈ E :=
      (mem_inter.mp (show v₀ ∈ E ∩ f i from he'.symm ▸ mem_singleton_self _)).1
    obtain ⟨u,hu,huj⟩ := touches.mp (ho j).2.2 E he
    have hn' : u ≠ v₀ := fun h => hvj (h ▸ huj)
    have hev : ({v₀,u} : Finset V) ∈ H := by
      have hh : ({v₀,u} : Finset V) = E := by
        apply eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hu))
        rw [card_pair hn'.symm]
        exact (hr E he).2.2
      rwa [hh]
    have hui : u ∉ f i := by
      intro h
      exact hn' (mem_singleton.mp (he' ▸ (mem_inter.mpr ⟨hu,h⟩ : u ∈ E ∩ f i)))
    refine ⟨u,mem_erase.mpr ⟨hn',hu⟩,adj_mem.mpr ⟨mem_sdiff.mpr ⟨?_,
      fun h => hui (core_in hi h)⟩,hev⟩⟩
    by_contra h
    exact p.bloc_isolated ho hv (mem_sdiff.mpr ⟨(ho j).1 huj,h⟩) hev
  simpa only [sites_price,deg] using (ho i).link hc hw hvi _ ha

theorem RowAt.graph_gain (p : RowAt f J P) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) : 1 ≤ extra W w f J P := by
  obtain ⟨v,hv⟩ := p.bloc_mem ho
  exact (p.bloc_degree hw hr hc ho hv).trans (vol_mono hw (adj_sub _ _ _))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

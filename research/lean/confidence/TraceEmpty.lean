import TraceBiclique

/-!
# Every nonreference class in a focused family is unpaid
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

theorem trace_lives (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hj : j ∈ J) (hx : v₀ ∈ f i) (hy : v₀ ∉ f j) :
    v₀ ∈ living W f J := mem_filter.mpr ⟨(ho i).1 hx,⟨filter_subset _ _,
      fun ht => (mem_omissions.mp (ht hi)).2 hx⟩,⟨j,mem_omissions.mpr ⟨hj,hy⟩⟩,v₀,rfl⟩

theorem trace_pair (ho : ∀ i, Pure H W w T (f i))
    (hx : f j ⊆ f i) (hw : ∀ v, 0 < w v) (hf : Injective f) : i = j := by
  by_contra h
  have hl : f j ⊂ f i := ⟨hx,fun h' => h (hf (Subset.antisymm h' hx))⟩
  obtain ⟨x,hx',hn⟩ := exists_of_ssubset hl
  have he : mass w (f i \ f j) = 0 := by
    unfold mass
    rw [sum_sdiff_eq_sub hx,(ho i).2.1,(ho j).2.1,sub_self]
  have hh : 0 < mass w (f i \ f j) :=
    sum_pos (fun x _ => hw x) ⟨x,mem_sdiff.mpr ⟨hx',hn⟩⟩
  exact hh.ne' he

theorem Failure.no_slots (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (R : Finset V) :
    slots w (living W f J ∩ f i) (adj H (living W f J \ f i)) R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro B hb
  obtain ⟨he,hm⟩ := mem_filter.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hf⟩ := mem_inter.mp hx
  have ht : 1 ≤ mass w (adj H (living W f J \ f i) x) := by
    refine (omitted_neighbors_unit hw hr hc ho hx hi hf).trans (vol_mono hw ?_)
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact adj_mem.mpr ⟨mem_sdiff.mpr ⟨(adj_mem.mp hy).1,hn⟩,(adj_mem.mp hy).2⟩
  refine hm.not_gt (a.no_biclique ho
    ((filter_subset _ _).trans (sdiff_subset.trans inter_subset_left))
    ((adj_sub H _ _).trans sdiff_subset) ?_ ht)
  intro y hy v hv
  rw [←(mem_filter.mp hy).2] at hv
  exact (adj_mem.mp hv).2

theorem Failure.paid_iff (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hj : j ∈ P) :
    paidTrace H W w f J i P j ↔ j = i := by
  constructor
  · intro h
    refine (trace_pair ho ?_ hw a.fam.inj).symm
    intro x hx
    by_contra hn
    obtain ⟨B,hb,_⟩ := h x (mem_sdiff.mpr ⟨trace_lives ho
      ((traceParts_info hp).2.1 hj) hi hx hn,hn⟩) hx
    rw [a.no_slots hw hr hc ho hi] at hb
    exact notMem_empty _ hb
  rintro rfl v hv h
  exact False.elim ((mem_sdiff.mp hv).2 h)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import JointExchange

/-!
# A unit of mass in one neighborhood class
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

theorem exchangeFree.paid (h : exchangeFree H w (f i) (f j))
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hp : P ∈ traceParts W f J i) (hj : j ∈ P) :
    paidTrace H W w f J i P j := by
  let E := living W f J ∩ f i
  let U := living W f J \ f i
  let A := E \ f j
  have ha : A ⊆ f i \ f j := sdiff_subset_sdiff inter_subset_right Subset.rfl
  have hn (x) (hx : x ∈ A) : adj H U x ⊆ f j := by
    intro y hy
    obtain ⟨z,hz,hf⟩ := touches.mp (ho j).2.2 _ (adj_mem.mp hy).2
    rcases mem_insert.mp hz with rfl|h
    · exact False.elim ((mem_sdiff.mp hx).2 hf)
    exact (mem_singleton.mp h) ▸ hf
  intro v hv hjv
  have ht : 1 ≤ mass w (adj H E v \ f j) := joint_atom_unit hw hr hc ho hp hv hj hjv
  have ne : (adj H E v \ f j).Nonempty := by
    by_contra! hh
    norm_num [hh,mass] at ht
  obtain ⟨x,hx⟩ := ne
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have had : (adj H A v).Nonempty :=
    ⟨x,adj_mem.mpr ⟨mem_sdiff.mpr ⟨(adj_mem.mp hx).1,hx'⟩,(adj_mem.mp hx).2⟩⟩
  by_cases hl : ∀ y ∈ adj H A v, w y < 1
  case neg =>
    push Not at hl
    obtain ⟨y,hy,hwy⟩ := hl
    obtain ⟨hy,he⟩ := adj_mem.mp hy
    refine ⟨adj H U y,mem_filter.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hy).1,?_⟩,
      adj_mem.mpr ⟨hv,by rwa [pair_comm]⟩,hn y hy⟩
    have hh : 1 ≤ mass w {y} := by simpa [mass] using hwy
    exact hh.trans (vol_mono hw (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨(mem_sdiff.mp hy).1,fun h => (mem_sdiff.mp hy).2 (mem_inter.mp h).2⟩,rfl⟩)))
  obtain ⟨x,hx,hv',p,hu,he⟩ := h.private_row ho ha (U:=U)
    (fun _ h => (mem_sdiff.mp h).2) hv hjv had hl
  refine ⟨adj H U x,mem_filter.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hx).1,?_⟩,hv',hn x hx⟩
  refine (joint_atom_unit hw hr hc ho hp (adj_mem.mp hu).1 hj (hn x hx hu)).trans
    (vol_mono hw ?_)
  intro y hy
  obtain ⟨hy,hf⟩ := mem_sdiff.mp hy
  obtain ⟨hy,he'⟩ := adj_mem.mp hy
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,fun h => hf (mem_inter.mp h).2⟩,
    he y (mem_sdiff.mpr ⟨hy,hf⟩) (by rwa [pair_comm])⟩

theorem joint_exchange (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (he : ∀ P ∈ traceParts W f J i, ∃ j ∈ P, exchangeFree H w (f i) (f j)) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ := by
  refine joint_paid hw ho hi fun P hp => ?_
  obtain ⟨j,hj,ht⟩ := he P hp
  exact ⟨j,hj,ht.paid hw hr hc ho hp hj⟩

theorem LightPathFree.tally (h : LightPathFree H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ := by
  refine joint_exchange hw hr hc ho hi fun P hp => ?_
  obtain ⟨j,hj⟩ := (traceParts_info hp).1
  exact ⟨j,hj,h.exchange (ho i).1 (ho j).1⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

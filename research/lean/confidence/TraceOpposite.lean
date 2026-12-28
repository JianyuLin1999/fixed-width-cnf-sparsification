import TraceBoundary
import TraceShore

/-!
# The common price of all trace classes disjoint from a given trace of purchases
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

/-- Outside cover i the additional purchases by j and k do not overlap. -/
def opposite (f : I → Finset V) (J : Finset I) (i j : I) : Finset I :=
  J.filter fun k => Disjoint (f j \ f i) (f k \ f i)

theorem trace_one_side (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) (hf : Injective f) :
    1 ≤ mass w (f j \ f i) := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ f i ⊆ f j from
    fun h => hne (trace_pair ho h hw hf).symm)
  exact (trace_shore hw hr hc ho hi hj (mem_sdiff.mpr ⟨hx,hx'⟩)).trans
    (vol_mono hw (adj_sub H _ _))

theorem opposite_own (f : I → Finset V) (hi : i ∈ J) (j : I) : i ∈ opposite f J i j :=
  mem_filter.mpr ⟨hi,by simp⟩

theorem opposite_pool (ho : ∀ i, Pure H W w T (f i)) :
    traceFront H (living W f J) (f j \ f i) ⊆ pool W f J (opposite f J i j) := by
  intro v hv
  obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
  obtain ⟨hv,he⟩ := adj_mem.mp hv
  refine mem_sdiff.mpr ⟨mem_core.mpr ⟨(living_mem hv).1,fun k hk => ?_⟩,(living_mem hv).2⟩
  obtain ⟨y,hy,hy'⟩ := touches.mp (ho k).2.2 _ he
  rcases mem_insert.mp hy with rfl|hy
  · exact False.elim (disjoint_left.mp (mem_filter.mp hk).2 hx
      (mem_sdiff.mpr ⟨hy',(mem_sdiff.mp hx).2⟩))
  exact (mem_singleton.mp hy) ▸ hy'

theorem Failure.opposite_price (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    max 3 (6 - 2 * mass w (f i \ f j)) ≤ extra W w f J (opposite f J i j) := by
  refine le_trans ?_ (a.fam.mono (opposite_pool (i:=i) (j:=j) ho))
  exact a.boundary_max hw hr hc ho (trace_sub ho hj hi) (trace_sub ho hi hj)
    (trace_one_side hw hr hc ho hi hj hne a.fam.inj)
    (trace_one_side hw hr hc ho hj hi hne.symm a.fam.inj)
    (fun _ hx => trace_shore hw hr hc ho hj hi hx)
    (fun _ hx => trace_shore hw hr hc ho hi hj hx)

theorem Failure.opposite_drop (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    left W w f T (opposite f J i j) + 3 ≤ left W w f T J := by
  have ht := (max_le_iff.mp (a.opposite_price hw hr hc ho hi hj hne)).1
  unfold left
  linarith only [ht,extra_add (W:=W) (w:=w) (f:=f)
    (show opposite f J i j ⊆ J from filter_subset _ _)]

theorem Failure.opposite_eighth (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    8 * (opposite f J i j).card < J.card := by
  refine a.prior (by decide : 0 < 3) (filter_subset _ _) ⟨i,opposite_own f hi j⟩ ?_
  push_cast
  linarith only [a.opposite_drop hw hr hc ho hi hj hne]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

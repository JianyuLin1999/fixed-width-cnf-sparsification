import OmitReach
import OmitDepth

/-!
# Every part of a trace partition has bounded residual price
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

theorem Failure.trace_budget (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ⊆ J) (ha : living W f P ⊆ f i) :
    left W w f T P ≤ slackWeight W w f T J := by
  let L := living W f J
  let U := L \ f i
  let D := pool W f J P
  let Y := U \ D
  have hs : Y ⊆ L := sdiff_subset.trans sdiff_subset
  have hn (u : V) (hu : u ∈ Y) : u ∉ f i := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
  have hh : mass w Y ≤ mass w (D ∩ f i) := by
    refine a.reach hw hr hc ho hs ?_ ?_
    · intro u hu v hv he
      obtain ⟨x,hx,hx'⟩ := touches.mp (ho i).2.2 _ he
      rcases mem_insert.mp hx with rfl|hx
      · exact hn _ hu hx'
      exact hn v hv ((mem_singleton.mp hx) ▸ hx')
    intro v hv u hu he
    have he' : u ∉ core W f P :=
      fun h => (mem_sdiff.mp hu).2 (mem_sdiff.mpr ⟨h,(living_mem (hs hu)).2⟩)
    have hq (k) (hk : u ∉ f k) : v ∈ f k := by
      obtain ⟨x,hx,hx'⟩ := touches.mp (ho k).2.2 _ he
      rcases mem_insert.mp hx with rfl|hx
      · exact hx'
      exact False.elim (hk ((mem_singleton.mp hx) ▸ hx'))
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_core.mpr ⟨(living_mem hv).1,fun j hj =>
      hq j (trace_constant ha (living_mem (hs hu)).1 (hn u hu) he' hj)⟩,
      (living_mem hv).2⟩,hq i (hn u hu)⟩
  have hu : mass w U ≤ mass w D := by
    have hx : U ∩ D ⊆ D \ f i := fun v hv =>
      mem_sdiff.mpr ⟨(mem_inter.mp hv).2,(mem_sdiff.mp (mem_inter.mp hv).1).2⟩
    have he (A B : Finset V) : mass w (A \ B) + mass w (A ∩ B) = mass w A := by
      unfold mass
      rw [←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
        sdiff_union_inter]
    change mass w (U \ D) ≤ _ at hh
    linarith only [hh,he U D,he D (f i),a.fam.mono hx]
  have h₁ := a.active_price hi (Subset.refl L)
  have h₂ : mass w U + mass w (L ∩ f i) = mass w L := by
    unfold U mass
    rw [←sum_union (disjoint_sdiff_self_right.symm.mono_right inter_subset_right),
      sdiff_union_inter]
  have h₃ : mass w D + mass w (core W f J) = mass w (core W f P) := extra_add hp
  change left W w f T P ≤ 2 * left W w f T J - mass w L
  unfold left at *
  linarith only [hu,h₁,h₂,h₃]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

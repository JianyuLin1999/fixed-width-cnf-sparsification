import TraceTriangle
import TraceCircuit

/-!
# Neighborhood price of a full exchange or part of one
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

theorem trace_outside_step (hw : ∀ v, 0 < w v) (ho : ∀ i, Pure H W w T (f i))
    (hs : ∀ x ∈ A, 1 ≤ mass w (adj H B x)) (ha : (A \ f i).Nonempty)
    (hm : 1 ≤ mass w (stepSet D f i j)) :
    2 - mass w B ≤ mass w (stepSet (D \ B) f i j) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have ht : 1 ≤ mass w (B ∩ f i) := by
    refine (hs x hx).trans (vol_mono hw fun y hy => ?_)
    obtain ⟨z,hz,hz'⟩ := touches.mp (ho i).2.2 _ (adj_mem.mp hy).2
    rcases mem_insert.mp hz with rfl|hz
    · exact False.elim (hx' hz')
    exact mem_inter.mpr ⟨(adj_mem.mp hy).1,(mem_singleton.mp hz) ▸ hz'⟩
  have hd : Disjoint (B ∩ f i) (stepSet D f i j) :=
    disjoint_left.mpr fun _ hz hz' => (mem_sdiff.mp (mem_inter.mp hz').1).2 (mem_inter.mp hz).2
  have hu : (B ∩ f i) ∪ (stepSet D f i j) ⊆ B ∪ stepSet (D \ B) f i j := by
    intro y hy
    by_cases h : y ∈ B
    · exact mem_union_left _ h
    rcases mem_union.mp hy with hy|hy
    · exact False.elim (h (mem_inter.mp hy).1)
    obtain ⟨hy,hf⟩ := mem_inter.mp hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,h⟩,hn⟩,hf⟩)
  have hd' : Disjoint B (stepSet (D \ B) f i j) :=
    disjoint_left.mpr fun _ hz hz' =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hz').1).1).2 hz
  have he := vol_mono hw hu
  unfold vol at he
  rw [sum_union hd,sum_union hd'] at he
  unfold mass at ht hm ⊢
  linarith only [ht,hm,he]

theorem Failure.trace_boundary (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hA : A ⊆ living W f J) (hB : B ⊆ living W f J)
    (ha : 1 ≤ mass w A) (hb : 1 ≤ mass w B)
    (hs : ∀ x ∈ A, 1 ≤ mass w (adj H B x))
    (ht : ∀ y ∈ B, 1 ≤ mass w (adj H A y)) :
    3 ≤ mass w (traceFront H (living W f J) A) ∧
    3 * (2 - mass w B) ≤ mass w (traceFront H (living W f J) A \ B) := by
  obtain ⟨R,hR,ht,hu,hn⟩ := a.triangle ho hA hB ha hb hs ht
  have h (i) (hi : i ∈ R) (j) (hj : j ∈ R) (he : i ≠ j) :=
    trace_step hw hr hc ho hA (hR hi) (hn j hj i hi he.symm)
  refine ⟨by simpa using trace_circuit hw ht h,trace_circuit (f:=f) hw ht ?_⟩
  exact fun i hi j hj he => trace_outside_step hw ho hs (hu i hi).1 (h i hi j hj he)

theorem Failure.boundary_max (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hA : A ⊆ living W f J) (hB : B ⊆ living W f J)
    (ha : 1 ≤ mass w A) (hb : 1 ≤ mass w B)
    (hs : ∀ x ∈ A, 1 ≤ mass w (adj H B x))
    (ht : ∀ y ∈ B, 1 ≤ mass w (adj H A y)) :
    max 3 (6 - 2 * mass w B) ≤ mass w (traceFront H (living W f J) A) := by
  obtain ⟨h₁,h₂⟩ := a.trace_boundary hw hr hc ho hA hB ha hb hs ht
  have hsub : B ⊆ traceFront H (living W f J) A := by
    intro y hy
    have hh := ht y hy
    have hn : (adj H A y).Nonempty := by
      by_contra! h
      norm_num [mass,h] at hh
    obtain ⟨x,hx⟩ := hn
    exact mem_biUnion.mpr ⟨x,(adj_mem.mp hx).1,adj_mem.mpr
      ⟨hB hy,by rw [pair_comm];exact (adj_mem.mp hx).2⟩⟩
  refine max_le h₁ ?_
  unfold mass at h₂ ⊢
  rw [sum_sdiff_eq_sub hsub] at h₂
  linarith only [h₂]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

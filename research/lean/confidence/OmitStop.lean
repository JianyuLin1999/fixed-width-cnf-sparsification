import OmitGrowth
import OmitTrace

/-!
# Termination of repeated trace partitions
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

theorem TracePath.step (hp : TracePath W f J r P) (hi : i ∈ P)
    (hs : Q ⊆ P) (he : ∀ j ∈ Q, ∀ k ∈ Q,
      (living W f P \ f i) \ f j = (living W f P \ f i) \ f k) :
    TracePath W f J (r+1) Q := by
  rw [TracePath]
  refine ⟨P,hp,hs,i,hi,?_⟩
  intro v hv
  by_contra ht
  have hq := (mem_filter.mp hv).2
  obtain ⟨j,hj⟩ := hq.ne
  obtain ⟨j₁,j₂⟩ := mem_omissions.mp hj
  obtain ⟨k,hk,hk'⟩ := hq.some_out
  have hu := he j j₁ k hk
  have hf : v ∈ (living W f P \ f i) \ f j :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨living_sub hs hv,ht⟩,j₂⟩
  rw [hu] at hf
  exact hk' (mem_omissions.mpr ⟨hk,(mem_sdiff.mp hf).2⟩)

theorem Failure.trace_stop (a : Failure W w f T J m) (hp : TracePath W f J r P)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hd : 12 ≤ r ∨ ∀ v ∈ living W f P, (adj H (living W f J) v).card < 2^(r+1) + r) :
    P.card ≤ 1 := by
  have hn : ¬(living W f P).Nonempty := by
    intro he
    rcases hd with h|h
    · exact h.not_gt (a.trace_depth hp hw hr hc ho he).2
    obtain ⟨v,hv⟩ := he
    exact (h v hv).not_ge (a.trace_growth hp hw hr hc ho hv).2
  have hs (i) (hi : i ∈ P) (j) (hj : j ∈ P) : f i ⊆ f j := by
    intro v hv
    by_contra he
    exact hn ⟨v,mem_filter.mpr ⟨(ho i).1 hv,⟨filter_subset _ _,
      fun ht => (mem_omissions.mp (ht hi)).2 hv⟩,⟨j,mem_omissions.mpr ⟨hj,he⟩⟩,v,rfl⟩⟩
  exact card_le_one_iff.mpr fun hi hj =>
    a.fam.inj (Subset.antisymm (hs _ hi _ hj) (hs _ hj _ hi))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import TraceEmpty

/-!
# Exact counting of the unpaid part of every reference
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

theorem trace_singleton (hw : ∀ v, 0 < w v) (hf : Injective f)
    (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hp : P ∈ traceParts W f J i) (hi' : i ∈ P) :
    P = {i} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨hi',fun j hj => ?_⟩
  have hs : f j ⊆ f i := by
    intro v hv
    by_contra h
    have hh : v ∈ (living W f J \ f i) \ f i :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨trace_lives ho ((traceParts_info hp).2.1 hj) hi hv h,h⟩,h⟩
    rw [(traceParts_info hp).2.2 i hi' j hj] at hh
    exact (mem_sdiff.mp hh).2 hv
  exact (trace_pair ho hs hw hf).symm

theorem trace_own (hw : ∀ v, 0 < w v) (hf : Injective f)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    ({i} : Finset I) ∈ traceParts W f J i := by
  let P := J.filter fun k => traceKey W f J i k = traceKey W f J i i
  have hp : P ∈ traceParts W f J i := mem_image.mpr ⟨_,mem_image_of_mem _ hi,rfl⟩
  rwa [trace_singleton hw hf ho hi hp (mem_filter.mpr ⟨hi,rfl⟩)] at hp

theorem Failure.unpaid_exact (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    unpaid H W w f J i = (traceParts W f J i).erase {i} := by
  ext P
  rw [unpaid,mem_filter,mem_erase]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨fun he => ?_,hp⟩
    have hi' : i ∈ P := by simp [he]
    exact h ⟨i,hi',(a.paid_iff hw hr hc ho hi hp hi').mpr rfl⟩
  rintro ⟨hn,hp⟩
  refine ⟨hp,?_⟩
  rintro ⟨j,hj,h⟩
  have he := (a.paid_iff hw hr hc ho hi hp hj).mp h
  exact hn (trace_singleton hw a.fam.inj ho hi hp (he ▸ hj))

theorem Failure.unpaid_sum (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    (∑ P ∈ unpaid H W w f J i, P.card) = J.card - 1 := by
  have h := add_sum_erase (traceParts W f J i) card (trace_own hw a.fam.inj ho hi)
  rw [card_singleton,traceParts_sum] at h
  rw [a.unpaid_exact hw hr hc ho hi]
  omega

theorem Failure.unpaid_total (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) :
    (∑ i ∈ J, ∑ P ∈ unpaid H W w f J i, P.card) = J.card * (J.card - 1) := by
  rw [sum_congr rfl (fun i hi => a.unpaid_sum hw hr hc ho hi),sum_const,smul_eq_mul]

theorem Failure.all_exchanges (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    ¬ exchangeFree H w (f i) (f j) := by
  let P := J.filter fun k => traceKey W f J i k = traceKey W f J i j
  have hp : P ∈ traceParts W f J i := mem_image.mpr ⟨_,mem_image_of_mem _ hj,rfl⟩
  have hj' : j ∈ P := mem_filter.mpr ⟨hj,rfl⟩
  exact fun h => hne ((a.paid_iff hw hr hc ho hi hp hj').mp (h.paid hw hr hc ho hp hj')).symm

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

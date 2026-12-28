import TraceProduct

/-!
# All references below residual price six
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

theorem trace_six_full (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (ht : P.card < 2^⌊left W w f T P⌋₊)
    (hs : left W w f T J < 6)
    (hq : Q ∈ lowParts W w f J i P) :
    Q.card = 2^⌊left W w f T Q⌋₊ := by
  have a := of_optima hw hr hc hf ho
  obtain ⟨hb,hh⟩ := trace_spare ho hp ht
  have he : 2 ≤ left W w f T P :=
    le_trans (by exact_mod_cast hh) (Nat.floor_le (a.remaining (traceParts_info hp).1))
  have hd := a.overlap_drop hw hr hc ho hi hp hb
  exact a.low_full hw hr hc ho hi (by linarith only [he,hs,hd]) hq

theorem trace_six_meet (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (ht : P.card < 2^⌊left W w f T P⌋₊)
    (hs : left W w f T J < 6)
    (hq : Q ∈ traceParts W f J i) (hu : Q.card < 2^⌊left W w f T Q⌋₊) :
    1 ≤ mass w (purchase W f i P ∩ purchase W f i Q) := by
  by_contra! hd
  exact hu.ne (trace_six_full hw hr hc hf ho hi hp ht hs (mem_filter.mpr ⟨hq,hd⟩))

theorem trace_six_tally (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hs : left W w f T J < 6) :
    (∑ i ∈ J, ∑ P ∈ traceParts W f J i,
      2 * 2^⌊left W w f T P⌋₊ * (∑ Q ∈ lowParts W w f J i P, 2^⌊left W w f T Q⌋₊) *
        (2^⌊left W w f T P⌋₊ - P.card : ℕ)) ≤
    2^⌊left W w f T J⌋₊ * (∑ i ∈ J, ∑ P ∈ traceParts W f J i, (2^⌊left W w f T P⌋₊ - P.card : ℕ)) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun P hp => ?_
  by_cases ht : P.card < 2^⌊left W w f T P⌋₊
  · exact Nat.mul_le_mul_right _ (trace_six hw hr hc hf ho hi hp ht hs)
  simp [Nat.sub_eq_zero_of_le (not_lt.mp ht)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

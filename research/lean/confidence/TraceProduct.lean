import TraceWindow

/-!
# An unconditional capacity product when the class loses less than four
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

theorem trace_below_three (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (ht : left W w f T J < 3) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) = J.card ∧
      J.card ≤ 2^⌊left W w f T J⌋₊ := by
  have a := of_optima hw hr hc hf ho
  refine ⟨?_,a.four_count hw hr hc ho ⟨i,hi⟩ (by linarith only [ht])⟩
  exact (sum_congr rfl (fun P hp => (a.window_full hw hr hc ho hp hi
    (traceParts_info hp).2.1 ht).symm)).trans (traceParts_sum W f J i)

theorem Family.low_full (a : Family W w f T) (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hb : left W w f T (smallOverlap W w f J i P) < 3)
    (hq : Q ∈ lowParts W w f J i P) : Q.card = 2^⌊left W w f T Q⌋₊ := by
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  exact a.window_full hw hr hc ho hq (smallOverlap_own W w f hi P)
    (smallOverlap_sub ho hi hq hd) hb

theorem trace_local_product (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hb : 1 < P.card)
    (hs : left W w f T (smallOverlap W w f J i P) < 3) :
    2 * 2^⌊left W w f T P⌋₊ * (∑ Q ∈ lowParts W w f J i P, 2^⌊left W w f T Q⌋₊) ≤
      (2:ℕ)^⌊left W w f T J⌋₊ := by
  have a := of_optima hw hr hc hf ho
  have hn : (smallOverlap W w f J i P).Nonempty := ⟨i,smallOverlap_own W w f hi P⟩
  have hq : (∑ Q ∈ lowParts W w f J i P, 2^⌊left W w f T Q⌋₊) = (smallOverlap W w f J i P).card :=
    (sum_congr rfl (fun Q hQ => (a.low_full hw hr hc ho hi hs hQ).symm)).trans
      (lowParts_count ho hi P)
  rw [hq]
  refine (Nat.mul_le_mul_left _ (a.four_count hw hr hc ho hn (by linarith only [hs]))).trans ?_
  rw [mul_comm 2,←pow_succ,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_floor
  push_cast
  linarith only [a.overlap_drop hw hr hc ho hi hp hb,Nat.floor_le (a.remaining hn),
    Nat.floor_le (a.remaining (traceParts_info hp).1)]

theorem trace_product (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) (ht : left W w f T J < left W w f T P + 4) :
    2 * 2^⌊left W w f T P⌋₊ * (∑ Q ∈ lowParts W w f J i P, 2^⌊left W w f T Q⌋₊) ≤
      (2:ℕ)^⌊left W w f T J⌋₊ := by
  have hh := (of_optima hw hr hc hf ho).overlap_drop hw hr hc ho hi hp hb
  exact trace_local_product hw hr hc hf ho hi hp hb (by linarith only [hh,ht])

theorem trace_six (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) (ht : P.card < 2^⌊left W w f T P⌋₊)
    (hs : left W w f T J < 6) :
    2 * 2^⌊left W w f T P⌋₊ * (∑ Q ∈ lowParts W w f J i P, 2^⌊left W w f T Q⌋₊) ≤
      (2:ℕ)^⌊left W w f T J⌋₊ := by
  obtain ⟨hb,hh⟩ := trace_spare ho hp ht
  have he : 2 ≤ left W w f T P :=
    le_trans (by exact_mod_cast hh) (Nat.floor_le ((of_optima hw hr hc hf ho).remaining
      (traceParts_info hp).1))
  exact trace_product hw hr hc hf ho hi hp hb (by linarith only [hs,he])

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

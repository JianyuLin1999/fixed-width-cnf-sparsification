import TraceBudget

/-!
# Slack and the exceptional classes below one unit of overlap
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

theorem trace_spare (ho : ∀ i, Pure H W w T (f i))
    (hp : P ∈ traceParts W f J i) (ht : P.card < 2^⌊left W w f T P⌋₊) :
    1 < P.card ∧ 2 ≤ ⌊left W w f T P⌋₊ := by
  have hb : 1 < P.card := by
    have := card_pos.mpr (traceParts_info hp).1
    by_contra! hh
    obtain ⟨j,hj⟩ := card_eq_one.mp (show P.card = 1 by omega)
    rw [hj,singleton_left ho,card_singleton] at ht
    norm_num at ht
  refine ⟨hb,?_⟩
  by_contra! he
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show ⌊left W w f T P⌋₊ ≤ 1 by omega)
  omega

theorem Failure.spare_overlap (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ unpaid H W w f J i) (ht : P.card < 2^⌊left W w f T P⌋₊)
    (hq : Q ∈ unpaid H W w f J i) (hd : mass w (purchase W f i P ∩ purchase W f i Q) < 1) :
    ⌊left W w f T Q⌋₊ + 4 ≤ m := by
  obtain ⟨hb,hu⟩ := trace_spare ho (mem_filter.mp hp).1 ht
  have := a.overlap_price hw hr hc ho hi (mem_filter.mp hp).1 hb hq hd
  omega

theorem Failure.spare_full (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) (hm : m ≤ 5)
    (hp : P ∈ unpaid H W w f J i) (ht : P.card < 2^⌊left W w f T P⌋₊)
    (hq : Q ∈ unpaid H W w f J i) (hd : mass w (purchase W f i P ∩ purchase W f i Q) < 1) :
    Q.card = 2^⌊left W w f T Q⌋₊ := by
  refine le_antisymm (a.piece_count hw hr hc ho hl hi (mem_filter.mp hq).1) (le_of_not_gt ?_)
  intro hu
  have := (trace_spare ho (mem_filter.mp hq).1 hu).2
  have := a.spare_overlap hw hr hc ho hi hp ht hq hd
  omega

theorem Failure.spare_shared (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (hm : m ≤ 5)
    (hp : P ∈ unpaid H W w f J i) (ht : P.card < 2^⌊left W w f T P⌋₊)
    (hq : Q ∈ unpaid H W w f J i) (hu : Q.card < 2^⌊left W w f T Q⌋₊) :
    1 ≤ mass w (purchase W f i P ∩ purchase W f i Q) := by
  by_contra! hd
  have := (trace_spare ho (mem_filter.mp hq).1 hu).2
  have := a.spare_overlap hw hr hc ho hi hp ht hq hd
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

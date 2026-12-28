import TracePartners

/-!
# Joint tally of ordered pairs of classes over all references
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

theorem Failure.cross_tally (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k) :
    (∑ i ∈ J, ∑ P ∈ unpaid H W w f J i,
      ∑ Q ∈ partners H W w f J i P, P.card * Q.card) ≤
    J.card * (J.card - 1) * (2^(m-3) - 1) := by
  rw [← a.unpaid_total hw hr hc ho,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  refine sum_le_sum fun P hp => ?_
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ (a.partner_limit hw hr hc ho hl hi hp)

theorem Failure.cross_capacity (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k) (hm : m ≤ 5) :
    (∑ i ∈ J, ∑ P ∈ unpaid H W w f J i,
      ∑ Q ∈ partners H W w f J i P, 2^⌊left W w f T P⌋₊ * 2^⌊left W w f T Q⌋₊) ≤
    J.card * (J.card - 1) * (2^(m-3) - 1) := by
  refine le_trans (le_of_eq ?_) (a.cross_tally hw hr hc ho hl)
  refine sum_congr rfl fun i hi => sum_congr rfl fun P hp => sum_congr rfl fun Q hq => ?_
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  rw [a.disjoint_full hw hr hc ho hl hi hp hq hd hm,
    a.disjoint_full hw hr hc ho hl hi hq hp hd.symm hm]

theorem Failure.slack_meets (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) (hm : m ≤ 5)
    (hp : P ∈ unpaid H W w f J i)
    (ht : P.card < 2^⌊left W w f T P⌋₊) (hq : Q ∈ unpaid H W w f J i) :
    ((purchase W f i P) ∩ (purchase W f i Q)).Nonempty := by
  rw [←not_disjoint_iff_nonempty_inter]
  exact fun hd => ht.ne (a.disjoint_full hw hr hc ho hl hi hq hp hd.symm hm)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

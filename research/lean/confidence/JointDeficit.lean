import JointInduct
import JointCover
import JointSorted

/-!
# The missing capacity must occur in whole trace classes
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

def unpaid (H : Graph V) (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (J : Finset I) (i : I) : Finset (Finset I) :=
  (traceParts W f J i).filter fun P => ¬ ∃ j ∈ P, paidTrace H W w f J i P j

/-- Every label of an unpaid class has an obstructed exchange. -/
theorem unpaid_exchange (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hp : P ∈ unpaid H W w f J i) (hj : j ∈ P) :
    ¬ exchangeFree H w (f i) (f j) := by
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  exact fun he => hn ⟨j,hj,he.paid hw hr hc ho hp hj⟩

theorem Failure.joint_deficit (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) :
    J.card - 2^⌊left W w f T J⌋₊ ≤ ∑ P ∈ unpaid H W w f J i, P.card := by
  let S := traceParts W f J i
  let p := fun P => ∃ j ∈ P, paidTrace H W w f J i P j
  have h₁ := joint_paid_sub (show S.filter p ⊆ traceParts W f J i from filter_subset _ _)
    hw ho hi (fun _ hp => (mem_filter.mp hp).2)
  have h₂ : ∑ P ∈ S.filter p, P.card ≤ 2^⌊left W w f T J⌋₊ := by
    refine le_trans (sum_le_sum fun P hp => ?_) h₁
    have hq : P ∈ traceParts W f J i := (mem_filter.mp hp).1
    have ht : left W w f T P < m := by
      linarith only [a.joint_drop hw hr hc ho hi hq,a.cap]
    have hk : ⌊left W w f T P⌋₊ < m :=
      (Nat.floor_lt (a.fam.remaining (traceParts_info hq).1)).mpr ht
    exact hl _ hk _ (traceParts_info hq).2.1 (Nat.lt_floor_add_one _)
  have he : (∑ P ∈ S.filter p, P.card) + (∑ P ∈ unpaid H W w f J i, P.card) = J.card :=
    (sum_filter_add_sum_filter_not S p card).trans (traceParts_sum W f J i)
  omega

theorem Failure.unpaid_count (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) :
    J.card - 2^⌊left W w f T J⌋₊ ≤ (unpaid H W w f J i).card * 2048 := by
  refine (a.joint_deficit hw hr hc ho hl hi).trans ?_
  rw [←Nat.nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun P hp => ?_
  have hq := (mem_filter.mp hp).1
  exact a.trace_minimal hw hr hc ho hi (traceParts_info hq).2.1 (traceParts_living hq) hl

theorem Failure.joint_obstruction (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) :
    (unpaid H W w f J i).Nonempty ∧
    ¬ orderedTests (living W f J \ f i) J f (adj H (living W f J ∩ f i)) := by
  obtain ⟨h₁,h₂⟩ := a.joint_minimal hw hr hc ho hl hi
  refine ⟨card_pos.mp ?_,fun h => h₂.not_ge (h₁.trans (joint_sorted hw hr hc ho hi h))⟩
  have := a.unpaid_count hw hr hc ho hl hi
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

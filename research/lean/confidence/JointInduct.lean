import JointMass

/-!
# Trace capacities in induction and at a first failing level
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P : Finset I} {i : I} {m : ℕ}

/-- A nontrivial family has no trace part containing every label. -/
theorem Family.trace_proper (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hj : 1 < J.card) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) : P ⊂ J := by
  refine ⟨(traceParts_info hp).2.1,fun hs => ?_⟩
  have hd : living W f J ⊆ f i := (living_sub hs).trans (traceParts_living hp)
  have he := active_left ho hi
  rw [inter_eq_left.mpr hd] at he
  linarith only [he,a.joint_mass ho hj]

/-- It suffices to find one reference cover meeting the sum bound
in each nonempty restriction. -/
theorem joint_induct (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (h : ∀ P ⊆ J, P.Nonempty → ∃ i ∈ P,
      ∑ Q ∈ traceParts W f P i, (2:ℕ)^⌊left W w f T Q⌋₊ ≤ 2^⌊left W w f T P⌋₊) :
    J.card ≤ 2^⌊left W w f T J⌋₊ := by
  have a := of_optima hw hr hc hi ho
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hj : 1 < J.card
    · obtain ⟨i,hi',ht⟩ := h J Subset.rfl (card_pos.mp (by omega))
      refine le_trans ?_ ht
      rw [←traceParts_sum W f J i]
      refine sum_le_sum fun Q hQ => ?_
      have hs := a.trace_proper ho hj hi' hQ
      exact ih Q hs fun P hp => h P (hp.trans hs.1)
    exact (le_of_not_gt hj).trans (Nat.one_le_pow _ 2 (by decide))

/-- Each part loses at least one unit of residual price. -/
theorem Failure.joint_drop (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hp : P ∈ traceParts W f J i) :
    left W w f T P ≤ left W w f T J - 1 := by
  have hj : 1 < J.card := lt_of_le_of_lt (Nat.one_le_pow m 2 (by decide)) a.size
  have ht := a.trace_budget hw hr hc ho hi (traceParts_info hp).2.1 (traceParts_living hp)
  unfold slackWeight at ht
  linarith only [ht,a.fam.joint_mass ho hj]

/-- At a least failing level all parts are covered by the lower-level
induction hypothesis, so every reference exceeds the parent capacity. -/
theorem Failure.joint_minimal (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ k : ℕ, k < m → ∀ Q ⊆ J, left W w f T Q < (k:ℝ)+1 → Q.card ≤ 2^k)
    (hi : i ∈ J) :
    J.card ≤ ∑ Q ∈ traceParts W f J i, (2:ℕ)^⌊left W w f T Q⌋₊ ∧
      2^⌊left W w f T J⌋₊ < J.card := by
  constructor
  · rw [←traceParts_sum W f J i]
    refine sum_le_sum fun Q hQ => ?_
    obtain ⟨hn,hs,_⟩ := traceParts_info hQ
    have ht : left W w f T Q < m := by
      linarith only [a.joint_drop hw hr hc ho hi hQ,a.cap]
    have hk : ⌊left W w f T Q⌋₊ < m :=
      (Nat.floor_lt (a.fam.remaining hn)).mpr ht
    exact hl _ hk _ hs (Nat.lt_floor_add_one _)
  have hn : J.Nonempty := card_pos.mp (lt_trans (by positivity) a.size)
  have hk : ⌊left W w f T J⌋₊ < m+1 :=
    (Nat.floor_lt (a.fam.remaining hn)).mpr (by push_cast;exact a.cap)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hk)) a.size

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

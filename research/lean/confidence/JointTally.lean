import JointMoment
import JointPool

/-!
# Higher binomial moments of the trace partitions
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Fragments Profile Pivotal
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P : Finset I} {t k m r : ℕ}

/-- Only groups admitting a common reference need a mass lower bound. -/
theorem Failure.joint_tally_supported (a : Failure W w f T J m) (ht : 0 < t) (hk : 0 < k)
    (he : ∀ P ∈ J.powersetCard t, (jointRefs W f J P).Nonempty →
      (k : ℝ) ≤ mass w (living W f P)) :
    2^k * (∑ i ∈ J, ∑ Q ∈ traceParts W f J i, Q.card.choose t) ≤
      J.card.choose t * (J.card - 1) := by
  rw [joint_moment W f J ht,mul_sum,← card_powersetCard,← Nat.nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro P hp
  rcases (jointRefs W f J P).eq_empty_or_nonempty with hn|hn
  · simp [hn]
  exact Nat.le_sub_one_of_lt (a.joint_refs (mem_powersetCard.mp hp).1 hk (he P hp hn))

theorem Failure.joint_tally (a : Failure W w f T J m) (ht : 0 < t) (hk : 0 < k)
    (he : ∀ P ∈ J.powersetCard t, (k : ℝ) ≤ mass w (living W f P)) :
    2^k * (∑ i ∈ J, ∑ Q ∈ traceParts W f J i, Q.card.choose t) ≤
      J.card.choose t * (J.card - 1) :=
  a.joint_tally_supported ht hk fun P hp _ => he P hp

/-- Pair collisions cost two units regardless of the level. -/
theorem Failure.joint_tally_two (a : Failure W w f T J m)
    (ho : ∀ i, Pure H W w T (f i)) :
    4 * (∑ i ∈ J, ∑ Q ∈ traceParts W f J i, Q.card.choose 2) ≤
      J.card.choose 2 * (J.card - 1) := by
  refine a.joint_tally (t:=2) (k:=2) (by decide) (by decide) ?_
  intro P hp
  have hn : 1 < P.card := by rw [(mem_powersetCard.mp hp).2]; decide
  push_cast
  linarith only [a.fam.joint_mass ho hn,a.fam.joint_price hn]

/-- A group with a common reference has residual price strictly below the
failing level. Thus lower-level bounds apply even when the moment order is large. -/
theorem Failure.joint_tally_minimal (a : Failure W w f T J m)
    (ho : ∀ i, Pure H W w T (f i))
    (hl : ∀ l : ℕ, l < m → ∀ Q ⊆ J, left W w f T Q < (l:ℝ)+1 → Q.card ≤ 2^l)
    (ht : 1 < t) :
    2^(1 + Nat.clog 2 t) * (∑ i ∈ J, ∑ Q ∈ traceParts W f J i, Q.card.choose t) ≤
      J.card.choose t * (J.card - 1) := by
  refine a.joint_tally_supported (by omega : 0 < t) (by omega : 0 < 1 + Nat.clog 2 t) ?_
  intro P hp hn
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  have hm := a.fam.joint_mass ho (show 1 < P.card by omega)
  have hp' : 0 ≤ left W w f T P := a.fam.remaining (card_pos.mp (by omega))
  have hu : ⌊left W w f T P⌋₊ < m := by
    have hh : (⌊left W w f T P⌋₊ : ℝ) < m := by
      linarith only [Nat.floor_le hp',hm,a.fam.remaining hn,a.fam.joint_drop hs,a.cap]
    exact_mod_cast hh
  have hc' : Nat.clog 2 t ≤ ⌊left W w f T P⌋₊ :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr
      (hc ▸ hl _ hu P hs (Nat.lt_floor_add_one _))
  have hh : (Nat.clog 2 t : ℝ) ≤ (⌊left W w f T P⌋₊ : ℝ) := by exact_mod_cast hc'
  push_cast
  exact (add_le_add le_rfl (hh.trans (Nat.floor_le hp'))).trans hm

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import BlockOptions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Phase3.OrderCertificates

open Finset BlockOptions

/-- If i is read last among the coordinates of its certificate, the
    certified letter cannot occur in any extension of the observed prefix. -/
theorem unavailable_of_last {t : ℕ} {A : Type*} [Fintype A]
    {S : Finset (Word t A)} {w : Word t A} {i : Fin t} {a : A} {T : Finset (Fin t)}
    (block : BlocksExtension S w i a T) (π : Order t)
    (last : ∀ j ∈ T, π j ≤ π i) : a ∉ options S w π i := by
  classical
  intro ha
  obtain ⟨v,hv,hvi,agree⟩ := (mem_filter.mp ha).2
  apply block.2 v hv hvi
  intro j hj hji
  exact agree j (lt_of_le_of_ne (last j hj) (π.injective.ne hji))

/-- Encode each order by the last member j of T and the order obtained by
    swapping i and j. The latter order excludes a. Swapping back recovers
    the original order, so the encoding is injective. -/
theorem orders_le_blocked {t : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    {S : Finset (Word t A)} {w : Word t A} {i : Fin t} {a : A} {T : Finset (Fin t)}
    (block : BlocksExtension S w i a T) :
    Fintype.card (Order t) ≤ T.card * (univ.filter (fun π : Order t => a ∉ options S w π i)).card := by
  classical
  let bad := univ.filter (fun π : Order t => a ∉ options S w π i)
  have chooseLast (π : Order t) := T.exists_max_image π ⟨i,block.1⟩
  let last (π : Order t) := (chooseLast π).choose
  have memLast (π : Order t) : last π ∈ T := (chooseLast π).choose_spec.1
  let swapped (π : Order t) := (Equiv.swap i (last π)).trans π
  have inBad (π : Order t) : swapped π ∈ bad := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, unavailable_of_last block _ ?_⟩
    intro j hj
    simp only [swapped, Equiv.trans_apply, Equiv.swap_apply_left]
    apply (chooseLast π).choose_spec.2
    by_cases hi : j = i
    · simpa only [hi, Equiv.swap_apply_left] using memLast π
    by_cases hl : j = last π
    · simpa only [hl, Equiv.swap_apply_right] using block.1
    · rwa [Equiv.swap_apply_of_ne_of_ne hi hl]
  let enc (π : Order t) : T × bad :=
    (⟨last π, memLast π⟩, ⟨swapped π, inBad π⟩)
  have inj : Function.Injective enc := by
    intro π σ h
    have hj : last π = last σ := congrArg (fun x : T × bad => x.1.val) h
    have he : (Equiv.swap i (last π)).trans π = (Equiv.swap i (last σ)).trans σ :=
      congrArg (fun x : T × bad => x.2.val) h
    rw [← hj] at he
    apply Equiv.ext
    intro x
    simpa only [Equiv.trans_apply, Equiv.swap_apply_self] using
      congrArg (fun z : Order t => z ((Equiv.swap i (last π)) x)) he
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective enc inj

/-- The mean number of available letters falls by at least 1/k for each
    denied letter, even when different certificates overlap. -/
theorem sum_options {t : ℕ} {A : Type*} [Fintype A]
    (S : Finset (Word t A)) (w : Word t A) (i : Fin t) {k : ℕ} (hk : 0 < k)
    (cert : ∀ a ∈ denied S w i, ∃ T : Finset (Fin t), T.card ≤ k ∧ BlocksExtension S w i a T) :
    (∑ π : Order t, ((options S w π i).card : ℝ)) ≤
      (Fintype.card (Order t) : ℝ)*((Fintype.card A : ℝ) - ((denied S w i).card : ℝ)/k) := by
  classical
  let bad (a : A) := (univ.filter fun π : Order t => a ∉ options S w π i).card
  let d := denied S w i
  let o := Fintype.card (Order t)
  have each (a : A) (ha : a ∈ d) : o ≤ k*bad a := by
    obtain ⟨T,hkT,block⟩ := cert a ha
    exact (orders_le_blocked block).trans (Nat.mul_le_mul_right _ hkT)
  have misses : d.card*o ≤ k * ∑ a, bad a := by
    calc
      d.card*o = ∑ _a ∈ d, o := by simp
      _ ≤ ∑ a ∈ d, k*bad a := sum_le_sum each
      _ = k*∑ a ∈ d, bad a := (mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (subset_univ d) (by intros; omega))
  have flip : (∑ a, bad a) = ∑ π : Order t, (univ.filter fun a => a ∉ options S w π i).card := by
    unfold bad
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have split (π : Order t) : (options S w π i).card +
      (univ.filter fun a => a ∉ options S w π i).card = Fintype.card A := by
    simpa only [filter_mem_eq_inter, univ_inter, card_univ] using
      (card_filter_add_card_filter_not (s:=univ) (fun a => a ∈ options S w π i))
  have counts : (∑ π : Order t, (options S w π i).card) + (∑ a, bad a) = o*Fintype.card A := by
    rw [flip, ← sum_add_distrib]
    simp only [split, sum_const, card_univ, Nat.nsmul_eq_mul, o]
  let observed := ∑ π : Order t, ((options S w π i).card : ℝ)
  let absent := ∑ a, (bad a : ℝ)
  have hh : (d.card:ℝ)*o ≤ (k:ℝ)*absent := by
    dsimp only [absent]; exact_mod_cast misses
  have ee : observed+absent = (o:ℝ)*Fintype.card A := by
    dsimp only [observed,absent]; exact_mod_cast counts
  change observed ≤ (o:ℝ)*((Fintype.card A:ℝ) - (d.card:ℝ)/k)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  field_simp
  nlinarith only [hh, congrArg (fun z : ℝ => z*(k:ℝ)) ee]

end Phase3.OrderCertificates

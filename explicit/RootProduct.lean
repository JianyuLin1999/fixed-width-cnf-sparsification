import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! A finite-field sampler count. The result actually holds over any field.
    The functional is a linear functional on polynomials, nonzero on one
    of 1,X,...,X^r. It can equivalently be specified by r+1 coefficients.
    The sharp bound is an unordered version of Datta and Johnsen,
    "Codes from symmetric polynomials", Theorem 2.1 (arXiv:2201.01930).
    This file proves the bound and provides an extremizer. -/
namespace RootProduct
open Polynomial Finset
open scoped Classical
variable {F : Type*} [Field F]

noncomputable def rootProd (I : Finset F) : F[X] := ∏ x ∈ I, (X - C x)

def detects (L : F[X] →ₗ[F] F) (r : ℕ) : Prop := ∃ i ≤ r, L (X^i) ≠ 0

noncomputable def step (L : F[X] →ₗ[F] F) (a : F) : F[X] →ₗ[F] F :=
  L.comp (LinearMap.mulLeft F (X - C a))

private theorem step_monomial (L : F[X] →ₗ[F] F) (a : F) (i : ℕ) :
    step L a (X^i) = L (X^(i+1)) - a * L (X^i) := by
  change L ((X-C a)*X^i) = _
  rw [sub_mul, ← pow_succ', ← Polynomial.smul_eq_C_mul, map_sub, map_smul]
  rfl

theorem one_direction_survives (L : F[X] →ₗ[F] F) (r : ℕ) (h : detects L (r+1))
    {a b : F} (ab : a ≠ b) : detects (step L a) r ∨ detects (step L b) r := by
  classical
  by_contra! hh
  obtain ⟨ha,hb⟩ := hh
  have g (c : F) (hc : ¬ detects (step L c) r) (i : ℕ) (hi : i ≤ r) :
      L (X^(i+1)) = c * L (X^i) := by
    have hzero : step L c (X^i) = 0 := by
      by_contra hn
      exact hc ⟨i, hi, hn⟩
    exact sub_eq_zero.mp ((step_monomial L c i).symm.trans hzero)
  have z (i : ℕ) (hi : i ≤ r) : L (X^i) = 0 := by
    have eq := (g a ha i hi).symm.trans (g b hb i hi)
    exact (mul_eq_zero.mp (show (a-b)*L (X^i)=0 by rw [sub_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr ab)
  obtain ⟨i,hi,hn⟩ := h
  by_cases hsmall : i ≤ r
  · exact hn (z i hsmall)
  · have e : i = r+1 := by omega
    subst i
    exact hn (by rw [g a ha r le_rfl, z r le_rfl, mul_zero])

noncomputable def live (L : F[X] →ₗ[F] F) (S : Finset F) (r : ℕ) : Finset (Finset F) :=
  (S.powersetCard r).filter fun I => L (rootProd I) ≠ 0

private theorem split (L : F[X] →ₗ[F] F) (S : Finset F) {a : F} (ha : a ∉ S) (r : ℕ) :
    (live L (insert a S) (r+1)).card = (live L S (r+1)).card + (live (step L a) S r).card := by
  classical
  have ex {I : Finset F} (hI : I ∈ live (step L a) S r) : a ∉ I :=
    fun hi => ha ((mem_powersetCard.mp (mem_filter.mp hI).1).1 hi)
  have eq : live L (insert a S) (r+1) =
      live L S (r+1) ∪ (live (step L a) S r).image (insert a) := by
    unfold live
    rw [powersetCard_succ_insert ha, filter_union, filter_image]
    congr 2
    apply Finset.filter_congr
    intro I hI
    have hi : a ∉ I := fun hai => ha ((mem_powersetCard.mp hI).1 hai)
    simp [rootProd, hi, step, LinearMap.mulLeft_apply]
  have dj : Disjoint (live L S (r+1)) ((live (step L a) S r).image (insert a)) := by
    apply disjoint_left.mpr
    intro I hI hJ
    obtain ⟨J,_,rfl⟩ := mem_image.mp hJ
    exact ha ((mem_powersetCard.mp (mem_filter.mp hI).1).1 (mem_insert_self a J))
  rw [eq, card_union_of_disjoint dj, card_image_of_injOn]
  intro I hI J hJ hij
  have h' := congrArg (fun A : Finset F => A.erase a) hij
  simpa [erase_insert (ex hI), erase_insert (ex hJ)] using h'

theorem nonzero_count (L : F[X] →ₗ[F] F) (S : Finset F) (r : ℕ) (hL : detects L r) :
    (S.card-1).choose r ≤ (live L S r).card := by
  classical
  generalize hn : S.card = n
  rw [← hn]
  induction n using Nat.strong_induction_on generalizing L S r with
  | h n ih =>
    cases r with
    | zero =>
      obtain ⟨i,hi,hw⟩ := hL
      have i0 : i = 0 := by omega
      subst i
      rw [Nat.choose_zero_right]
      apply Finset.card_pos.mpr
      refine ⟨∅, ?_⟩
      simpa [live, rootProd] using (show L 1 ≠ 0 by simpa using hw)
    | succ r =>
      by_cases small : S.card ≤ r+1
      · rw [Nat.choose_eq_zero_of_lt (by omega : S.card-1 < r+1)]
        exact Nat.zero_le _
      obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
      have good : ∃ x ∈ S, detects (step L x) r := by
        rcases one_direction_survives L r hL ab with h | h
        · exact ⟨a,ha,h⟩
        · exact ⟨b,hb,h⟩
      obtain ⟨x,hx,hh⟩ := good
      let U := S.erase x
      have hc : U.card = S.card-1 := card_erase_of_mem hx
      have hu : U.card < n := by omega
      have hxu : x ∉ U := notMem_erase _ _
      have he : insert x U = S := insert_erase hx
      have sp := split L U hxu r
      rw [he] at sp
      have h1 := ih U.card hu L U (r+1) hL rfl
      have h2 := ih U.card hu (step L x) U r hh rfl
      have ht : S.card-1 = (U.card-1)+1 := by omega
      rw [sp, ht, Nat.choose_succ_succ']
      omega

noncomputable def killed (L : F[X] →ₗ[F] F) (S : Finset F) (r : ℕ) : Finset (Finset F) :=
  (S.powersetCard r).filter fun I => L (rootProd I) = 0

private theorem partition (L : F[X] →ₗ[F] F) (S : Finset F) (r : ℕ) :
    (killed L S r).card + (live L S r).card = S.card.choose r := by
  classical
  simpa only [killed, live, card_powersetCard] using
    (card_filter_add_card_filter_not (s := S.powersetCard r) (fun I => L (rootProd I) = 0))

theorem zero_count (L : F[X] →ₗ[F] F) (S : Finset F) (r : ℕ) (hs : 0 < S.card)
    (hL : detects L (r+1)) : (killed L S (r+1)).card ≤ (S.card-1).choose r := by
  have lo := nonzero_count L S (r+1) hL
  have p := partition L S (r+1)
  have choose : S.card.choose (r+1) = (S.card-1).choose r + (S.card-1).choose (r+1) := by
    conv_lhs => rw [show S.card = (S.card-1)+1 by omega]
    exact Nat.choose_succ_succ' _ _
  omega

theorem zero_fraction (L : F[X] →ₗ[F] F) (S : Finset F) (r : ℕ) (hs : 0 < S.card)
    (hL : detects L (r+1)) :
    S.card * (killed L S (r+1)).card ≤ (S.card.choose (r+1))*(r+1) := by
  have hi := Nat.mul_le_mul_left S.card (zero_count L S r hs hL)
  have e := Nat.add_one_mul_choose_eq (S.card-1) r
  rw [show S.card-1+1 = S.card by omega] at e
  exact hi.trans_eq e

theorem eval_detects (a : F) (r : ℕ) : detects (Polynomial.leval a) r := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  simp [Polynomial.leval]

theorem evaluation_attains (S : Finset F) (r : ℕ) (a : F) (ha : a ∈ S) :
    (killed (Polynomial.leval a) S (r+1)).card = (S.card-1).choose r := by
  classical
  have live_eq : live (Polynomial.leval a) S (r+1) = (S.erase a).powersetCard (r+1) := by
    ext I
    simp only [live, mem_filter, mem_powersetCard]
    have ev : (Polynomial.leval a) (rootProd I) = 0 ↔ a ∈ I := by
      simp [Polynomial.leval, rootProd, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    rw [show (Polynomial.leval a) (rootProd I) ≠ 0 ↔ a ∉ I from not_congr ev]
    grind
  have lo := congrArg Finset.card live_eq
  rw [card_powersetCard, card_erase_of_mem ha] at lo
  have p := partition (Polynomial.leval a) S (r+1)
  have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨_,ha⟩)
  have choose : S.card.choose (r+1) = (S.card-1).choose r + (S.card-1).choose (r+1) := by
    conv_lhs => rw [show S.card = (S.card-1)+1 by omega]
    exact Nat.choose_succ_succ' _ _
  omega

#print axioms RootProduct.zero_fraction
#print axioms RootProduct.evaluation_attains
end RootProduct

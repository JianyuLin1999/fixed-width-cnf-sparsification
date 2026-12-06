import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Fourier estimates for families of tests invariant along prescribed additive directions.
    All sums use counting measure. The root-polynomial specialization is separate. -/
namespace ExplicitSpectrum
open Finset
open scoped BigOperators ComplexConjugate Classical
variable {V : Type*} [Fintype V] [AddCommGroup V]

noncomputable def ft (f : V → ℂ) (χ : AddChar V ℂ) : ℂ := ∑ x, f x * χ x

private theorem orth (x y : V) :
    ∑ χ : AddChar V ℂ, χ x * conj (χ y) = if x=y then (Fintype.card V : ℂ) else 0 := by
  simp_rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  simpa [← sub_eq_add_neg, sub_eq_zero] using AddChar.sum_apply_eq_ite (x-y)

theorem parseval (f : V → ℂ) :
    ∑ χ : AddChar V ℂ, ‖ft f χ‖^2 = (Fintype.card V : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', ft, map_sum, map_mul, sum_mul, mul_sum]
  calc
    _ = ∑ x : V, ∑ y : V, (f x * conj (f y)) *
       ∑ χ : AddChar V ℂ, χ x * conj (χ y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by simp [orth, mul_ite, mul_left_comm, mul_comm]

theorem ft_vanish (f : V → ℂ) (a : V) (hinv : ∀ x, f (x+a)=f x)
    (χ : AddChar V ℂ) (hχ : χ a ≠ 1) : ft f χ = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight a) (fun x => f x * χ x)
  change ∑ x, f (x+a) * χ (x+a) = ft f χ at e
  simp_rw [hinv, AddChar.map_add_eq_mul, ← mul_assoc] at e
  rw [← sum_mul] at e
  exact (mul_eq_zero.mp (show ft f χ * (χ a - 1) = 0 by
    change (∑ x, f x * χ x) * (χ a - 1) = 0
    rw [mul_sub, mul_one, e, ft, sub_self])).resolve_right (sub_ne_zero.mpr hχ)

private theorem normSumSq {ι : Type*} (T : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ T, z i‖^2 ≤ (T.card : ℝ) * ∑ i ∈ T, ‖z i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _).trans sq_sum_le_card_mul_sum_sq

/-- The average of centered functions constant along the respective directions
has small variance when few directions kill a nontrivial frequency. -/
theorem spectral {ι : Type*} (J : Finset ι) (a : ι → V) (B : ℝ)
    (hb : 0 ≤ B)
    (hit : ∀ χ : AddChar V ℂ, χ ≠ 0 → ((J.filter (fun i => χ (a i) = 1)).card : ℝ) ≤ B)
    (f : ι → V → ℂ) (inv : ∀ i ∈ J, ∀ x, f i (x+a i)=f i x)
    (ctr : ∀ i ∈ J, ∑ x, f i x = 0) :
    ∑ x, ‖∑ i ∈ J, f i x‖^2 ≤ B * ∑ i ∈ J, ∑ x, ‖f i x‖^2 := by
  classical
  have H (χ : AddChar V ℂ) : ‖∑ i ∈ J, ft (f i) χ‖^2 ≤ B * ∑ i ∈ J, ‖ft (f i) χ‖^2 := by
    by_cases hz : χ=0
    · subst χ
      have z (i) (hi : i ∈ J) : ft (f i) 0 = 0 := by simpa [ft] using ctr i hi
      rw [sum_eq_zero z]
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hb (sum_nonneg fun _ _ => sq_nonneg _)
    let J' := J.filter fun i => χ (a i) = 1
    have za (i) (hi : i ∈ J) (h : i ∉ J') : ft (f i) χ = 0 :=
      ft_vanish (f i) (a i) (inv i hi) χ (fun he => h (mem_filter.mpr ⟨hi,he⟩))
    have eq := sum_subset (filter_subset (fun i => χ (a i) = 1) J) za
    rw [← eq]
    exact (normSumSq J' _).trans (mul_le_mul (hit χ hz)
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) hb)
  have Fourier (χ : AddChar V ℂ) : ft (fun x => ∑ i ∈ J, f i x) χ = ∑ i ∈ J, ft (f i) χ := by
    simp only [ft, sum_mul]
    rw [sum_comm]
  apply le_of_mul_le_mul_left (a := (Fintype.card V : ℝ)) _ (by positivity)
  rw [← parseval, mul_left_comm, mul_sum]
  simp_rw [← parseval, Fourier]
  calc
    _ ≤ ∑ χ : AddChar V ℂ, B * ∑ i ∈ J, ‖ft (f i) χ‖^2 := sum_le_sum fun χ _ => H χ
    _ = _ := by rw [← mul_sum, sum_comm]

/-- Counting-measure form of the probability that no row hits a coefficient vector. -/
theorem missed_count {ι : Type*} (J : Finset ι) (a : ι → V) (B : ℝ)
    (hb : 0 ≤ B)
    (hit : ∀ χ : AddChar V ℂ, χ ≠ 0 → ((J.filter (fun i => χ (a i) = 1)).card : ℝ) ≤ B)
    (D : ι → Finset V) (inv : ∀ i ∈ J, ∀ x, x+a i ∈ D i ↔ x ∈ D i)
    (U : Finset V) (disj : ∀ x ∈ U, ∀ i ∈ J, x ∉ D i) :
    (U.card : ℝ) * (∑ i ∈ J, ((D i).card : ℝ)) ≤ B * (Fintype.card V : ℝ)^2 := by
  classical
  let N : ℝ := Fintype.card V
  have hn : 0 < N := by dsimp [N]; positivity
  let ind (i : ι) (x : V) : ℝ := if x ∈ D i then 1 else 0
  let d (i : ι) : ℝ := (D i).card/N
  let f i x : ℂ := (↑(ind i x - d i) : ℂ)
  have ic (i : ι) : ∑ x, ind i x = (D i).card := by simp [ind]
  have isq (i : ι) (x : V) : ind i x * ind i x = ind i x := by
    by_cases h : x ∈ D i <;> simp [ind,h]
  have Nd (i : ι) : N*d i = (D i).card := by dsimp [d]; field_simp
  have ctr (i : ι) : ∑ x, f i x = 0 := by
    have zz : ∑ x, (ind i x - d i) = 0 := by rw [sum_sub_distrib, ic]; simp [← Nd, N]
    simpa only [f, ← Complex.ofReal_sum, Complex.ofReal_zero] using congrArg Complex.ofReal zz
  have sf (i : ι) : ∑ x, ‖f i x‖^2 ≤ (D i).card := by
    have h1 (x : V) : ‖f i x‖^2 = ind i x - 2*d i * ind i x + d i^2 := by
      simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [isq i x]
    simp_rw [h1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ic]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    change ((D i).card:ℝ) - 2*d i * (D i).card + N * d i^2 ≤ (D i).card
    rw [← Nd]
    nlinarith [mul_nonneg hn.le (sq_nonneg (d i))]
  let M := ∑ i ∈ J, d i
  have Nm : N*M = ∑ i ∈ J, ((D i).card:ℝ) := by simp only [M, mul_sum, Nd]
  have low : (U.card : ℝ)*M^2 ≤ ∑ x, ‖∑ i ∈ J, f i x‖^2 := by
    calc
      _ = ∑ x ∈ U, ‖∑ i ∈ J, f i x‖^2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro x hx
        have eq (i) (hi : i ∈ J) : f i x = - (d i : ℂ) := by simp [f, ind, disj x hx i hi]
        rw [sum_congr rfl eq]
        simp [M, ← Complex.ofReal_sum]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have up := spectral J a B hb hit f
    (fun i hi x => by simp [f, ind, inv i hi x]) (fun i _ => ctr i)
  have tot := low.trans (up.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => sf i)) hb))
  rw [← Nm] at tot ⊢
  by_cases mpos : 0 < M
  · have c : (U.card : ℝ) * M ≤ B*N := by
      apply le_of_mul_le_mul_right (a := M) _ mpos
      nlinarith only [tot]
    nlinarith only [mul_le_mul_of_nonneg_right c hn.le]
  · have nonneg : 0 ≤ M := sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) hn.le
    have : M=0 := le_antisymm (le_of_not_gt mpos) nonneg
    simpa [this] using mul_nonneg hb (sq_nonneg N)

end ExplicitSpectrum

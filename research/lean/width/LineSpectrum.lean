import SpectralBridge
import Mathlib

/-! Adapted from Jianyu Lin, SpectralBridge.lean (Apache 2.0).
This version allows a whole family of translation directions per test.
Over an extension field one scalar translate alone would be insufficient. -/
namespace Flagship.Spectrum
open Finset ExplicitSpectrum
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [AddCommGroup V]

private theorem normSumSq {ι : Type*} (T : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ T, z i‖^2 ≤ (T.card : ℝ) * ∑ i ∈ T, ‖z i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _).trans sq_sum_le_card_mul_sum_sq

/-- The average of centered functions constant along the respective directions
has small variance when few directions kill a nontrivial frequency. -/
theorem line_spectral {ι K : Type*} (J : Finset ι) (a : ι → K → V) (B : ℝ)
    (hb : 0 ≤ B)
    (hit : ∀ χ : AddChar V ℂ, χ ≠ 0 → ((J.filter (fun i => ∀ u, χ (a i u) = 1)).card : ℝ) ≤ B)
    (f : ι → V → ℂ) (inv : ∀ i ∈ J, ∀ u x, f i (x+a i u)=f i x)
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
    let J' := J.filter fun i => ∀ u, χ (a i u) = 1
    have za (i) (hi : i ∈ J) (h : i ∉ J') : ft (f i) χ = 0 := by
      have hne : ¬ ∀ u, χ (a i u) = 1 := fun he => h (mem_filter.mpr ⟨hi,he⟩)
      obtain ⟨u,hu⟩ := not_forall.mp hne
      exact ft_vanish (f i) (a i u) (inv i hi u) χ hu
    have eq := sum_subset (filter_subset (fun i => ∀ u, χ (a i u) = 1) J) za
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


/-- Counting form of the variance estimate. The row means may differ. -/
theorem indicator_energy {ι K : Type*} [Fintype ι] (a : ι → K → V) (B : ℝ)
    (hb : 0 ≤ B)
    (hit : ∀ χ : AddChar V ℂ, χ ≠ 0 →
      ((univ.filter (fun i => ∀ u, χ (a i u) = 1)).card : ℝ) ≤ B)
    (g : ι → V → ℝ) (binary : ∀ i x, g i x * g i x = g i x)
    (inv : ∀ i u x, g i (x+a i u)=g i x)
    (d : ι → ℝ) (mean : ∀ i, (Fintype.card V : ℝ) * d i = ∑ x, g i x) :
    ∑ x, ((∑ i, g i x) - ∑ i, d i)^2 ≤ B * ∑ i, ∑ x, g i x := by
  let f (i : ι) (x : V) : ℂ := ↑(g i x - d i)
  have ctr (i : ι) (_ : i ∈ univ) : ∑ x, f i x = 0 := by
    have zz : ∑ x, (g i x - d i) = 0 := by
      rw [sum_sub_distrib, ← mean]
      simp
    simpa only [f, ← Complex.ofReal_sum, Complex.ofReal_zero] using congrArg Complex.ofReal zz
  have sf (i : ι) : ∑ x, ‖f i x‖^2 ≤ ∑ x, g i x := by
    have h1 (x : V) : ‖f i x‖^2 = g i x - 2*d i * g i x + d i^2 := by
      simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [binary i x]
    simp_rw [h1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mean]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (sq_nonneg (d i))]
  have eq (x : V) : ((∑ i, g i x) - ∑ i, d i)^2 = ‖∑ i, f i x‖^2 := by
    simp only [f, ← Complex.ofReal_sum, sum_sub_distrib, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [eq]
  exact (line_spectral univ a B hb hit f (fun i _ u x => by simp [f, inv]) ctr).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sf i) hb)

/-- Restricting to any half of the coefficient space costs a factor of two.
This specializes to R by using the leading-coefficient projection. -/
theorem restricted_variance {ι K : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → K → V) (r : ℝ) (hr : 0 ≤ r)
    (hit : ∀ χ : AddChar V ℂ, χ ≠ 0 →
      ((univ.filter (fun i => ∀ u, χ (a i u) = 1)).card : ℝ) ≤ r * Fintype.card ι)
    (g : ι → V → ℝ) (binary : ∀ i x, g i x * g i x = g i x)
    (inv : ∀ i u x, g i (x+a i u)=g i x)
    (ρ : ℝ) (total : ∑ i, ∑ x, g i x = ρ * Fintype.card ι * Fintype.card V)
    (R : Finset V) (half : Fintype.card V = 2 * R.card) :
    ∑ x ∈ R, ((∑ i, g i x) / (Fintype.card ι : ℝ) - ρ)^2 ≤
       2 * r * ρ * R.card := by
  let d := fun i => (∑ x, g i x) / Fintype.card V
  have hN : (0:ℝ) < Fintype.card V := by positivity
  have hM : (0:ℝ) < Fintype.card ι := by positivity
  have md : ∀ i, (Fintype.card V:ℝ) * d i = ∑ x, g i x := by
    intro i
    unfold d
    field_simp
  have hd : ∑ i, d i = ρ * Fintype.card ι := by
    unfold d
    rw [← sum_div, total]
    field_simp
  have h := indicator_energy a _ (by positivity) hit g binary inv d md
  rw [hd, total] at h
  have hs : (∑ x ∈ R, ((∑ i, g i x) - ρ * Fintype.card ι)^2) ≤ _ :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => sq_nonneg _)).trans h
  have scale (x : V) : ((∑ i, g i x) / (Fintype.card ι:ℝ) - ρ)^2 =
      ((∑ i, g i x) - ρ * Fintype.card ι)^2 / (Fintype.card ι:ℝ)^2 := by
    field_simp
  simp_rw [scale]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  apply hs.trans
  rw [half, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)
end
end Flagship.Spectrum

import TunedFinite

/-!
# Uniformity over all sound covers and arbitrary polynomial factors
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {δ D : ℝ} {P : ℕ → ℝ}

theorem Valid.positive (h : Valid k d) : 0 < k := lt_of_lt_of_le (by decide) h.hk

theorem Valid.capacity_pos (h : Valid k d) : 0 < capacity k d := by
  unfold capacity
  have := h.hd
  have := h.positive
  have hp : 0 < d := by omega
  positivity

theorem size_tendsto (hk : 0 < k) (d : ℕ) : Tendsto (size k d) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m (height_pos hk d)) tendsto_id

theorem repeated (h : Valid k d) : ∀ᶠ m : ℕ in atTop, 512000 ≤ (m:ℝ)*capacity k d := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (512000 / capacity k d))] with m hm
  exact (div_le_iff₀ h.capacity_pos).mp hm

def factor : ℝ := 1/512000

theorem factor_pos : 0 < factor := by norm_num [factor]

def rate (k d : ℕ) : ℝ := epsilon factor k d
theorem rate_pos (h : Valid k d) : 0 < rate k d := by
  have := h.capacity_pos
  have := height_pos h.positive d
  have := factor_pos
  unfold rate epsilon
  positivity

theorem rate_identity (h : Valid k d) (m : ℕ) :
    (2 : ℝ)^(rate k d * size k d m) * pieceMass factor k d m =
      (((2 : ℝ)^(factor * capacity k d / 2))^m)⁻¹ := by
  have hh := height_pos h.positive d
  unfold pieceMass rate epsilon size
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul]
  congr 1
  field_simp
  ring

theorem eventually_small (h : Valid k d) (hP : PolyBound P) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      P (size k d m) * (2 : ℝ)^(rate k d * size k d m) * pieceMass factor k d m < δ := by
  obtain ⟨A, l, _, hpol⟩ := hP
  have := factor_pos
  have := h.capacity_pos
  let r := (2 : ℝ)^(factor * capacity k d / 2)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt l hr).const_mul
    (A * (height k d : ℝ)^l)
  rw [mul_zero] at ht
  filter_upwards [(size_tendsto h.positive d).eventually hpol, ht.eventually_lt_const hδ] with m hm hlim
  rw [mul_assoc, rate_identity h]
  calc
    _ ≤ (A * (size k d m : ℝ)^l) * (r^m)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr (pow_nonneg (le_trans zero_le_one hr.le) _))
    _ = A * (height k d : ℝ)^l * ((m : ℝ)^l / r^m) := by
      rw [size, Nat.cast_mul, mul_pow, div_eq_mul_inv]
      ring
    _ < δ := hlim


end
end Flagship.Tuned

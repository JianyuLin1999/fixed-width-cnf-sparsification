import ExponentialMoments

/-!
# Exponential accuracy for all common neighborhoods needed by the marked test
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions Induced Signal Moments Blocks
variable {a b c d e x γ β W : ℝ}
open Links
variable {K Z : ℝ} {q : ℕ} {B : Point n}
open Packing
variable {σ η z : ℝ}
variable {l : ℕ} (m : Margins n j t h β γ σ Z)


include m

theorem Margins.pow_bound {s : ℕ} (hs : s ≤ h+2) : ((2:ℝ)^t)^s ≤ Z :=
  (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hs).trans m.edges

theorem Margins.tinyRows : 128*Z^(2+1+16) ≤ loss n 2 (t+t+1) := by
  rw [loss,show 2-1=1 by decide,Nat.choose_one_right,le_div_iff₀ (by positivity),
    pow_add _ (t+t),pow_one,pow_add (2:ℝ),← sq]
  have he := m.pow_bound (show 2 ≤ h+2 by omega)
  have hp := m.zpos
  have hc : 128*((2:ℝ)^t)^2*2 ≤ Z^2 := by
    rw [sq Z]
    linarith [mul_le_mul (show 256 ≤ Z from m.big) he (sq_nonneg _) hp.le]
  apply le_trans _ ((show Z^(2+1+16)*Z^2 ≤ (n:ℝ) from by rw [← pow_add];exact m.nPower (by decide)))
  linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Z^(2+1+16))]

theorem Margins.row_prob :
    prob (fails (fun H : Graph n 2 => Rows H (t+t) (tol Z))) ≤ Real.exp (-Z) := by
  have hr := m.lower
  have hq : 16*scale 2 n ≤ Z := by simpa only [pow_one] using m.polyBound (show 1 ≤ 4 by decide)
  refine rows_good (le_refl 2) m.size m.one ?_ ?_ m.tinyRows
  · rw [Nat.cast_add]; linarith [m.shorter]
  rw [← graph_log m.size]
  have hh : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_right hh m.rpos.le,le_self_pow₀ m.one (show (2:ℕ) ≠ 0 by decide)]

theorem Margins.calibrated (hr : Rows H (t+t) (tol Z))
    (ha : Accurate j (t+1) ((Z^3)⁻¹) H) :
    Calibrated H j t (tol Z) ((Z^3)⁻¹) := by
  have hp := m.zpos
  refine ⟨m.size,m.level,m.positive,ha,?_,(tol_pos hp).le,m.error,m.smallError,?_,?_⟩
  · intro X hx
    have hh := hr.single hx
    rw [loss,show 2-1=1 by decide,Nat.choose_one_right,div_eq_inv_mul,← one_div] at hh
    exact hh
  · exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ m.one (by decide : 3 ≤ 8))
  rw [tol,inv_pow,← pow_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  have hh : 16 ≤ Z^2 := by linarith [m.big,le_self_pow₀ m.one (show (2:ℕ) ≠ 0 by decide)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Z^(3*2))).trans_eq (by rw [← pow_add])

theorem Margins.badCost :
    h*(2*exceptionalSize t ((Z^3)⁻¹)*((t:ℝ)*2^t)^h/n) ≤ (Z^3)⁻¹ := by
  have hn := m.size
  have hz := m.zpos
  have ht : 40*h*(t:ℝ)^(h+1) ≤ Z := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) m.shorter _) (by positivity)).trans m.tests
  have hx := m.pow_bound (show h+1 ≤ h+2 by omega)
  have hr : 40*h*(t:ℝ)^(h+1)*((2:ℝ)^t)^(h+1)*Z^9 ≤ n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul ht hx (by positivity) hz.le)
      (by positivity)).trans (by rw [← sq,← pow_add]; exact m.nPower (by decide))
  rw [exceptionalSize,inv_pow,div_inv_eq_mul]
  field_simp
  simp only [pow_succ _ h,mul_pow] at hr ⊢
  linarith only [hr]

theorem Margins.testCost : 18*((Z^3)⁻¹)*((2:ℝ)^t)^2 ≤ Z⁻¹ := by
  have hp := m.zpos
  have he := mul_le_mul (show 18 ≤ Z by linarith [m.big])
    (m.pow_bound (show 2 ≤ h+2 by omega)) (sq_nonneg _) hp.le
  field_simp
  linarith only [he]

theorem Margins.tested (hr : Rows H (t+t) (tol Z))
    (ha : Accurate j (t+1) ((Z^3)⁻¹) H) :
    Plentiful j H ∧ Mixed H (layer j H) h t Z⁻¹ :=
  ⟨ha.plenty m.smallError m.size,(m.calibrated hr ha).mixed m.badCost m.testCost⟩

end
end Typical.Survival

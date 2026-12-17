import WindowFans

/-!
# Uniform overlap estimates in the critical window
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

theorem overlap_eventually_twice (hΔ : 2 ≤ Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 2*critical n Δ →
      overlapsBounded n (Δ+1) p (rate n (decay (Δ+1))) := by
  let d := Δ+1
  let a := decay d / (d.choose 2:ℝ)
  have hd : 3 ≤ d := by unfold d;omega
  have h₁ := decay_pos (show 0 < d by omega)
  have h₂ : 0 < d.choose 2 := Nat.choose_pos (by omega)
  have ha : 0 < a := by unfold a;positivity
  have ht : a * d.choose 2 ≤ decay d := (div_mul_cancel₀ _ (by positivity : (d.choose 2:ℝ) ≠ 0)).le
  filter_upwards [root_upper hΔ ha (by norm_num : (0:ℝ) ≤ 2),eventually_gt_atTop (0:ℕ)]
    with n hh hn
  intro p hp hp' i hi hi'
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hp'.trans hh) _)
    (by positivity)).trans ?_
  rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),←Real.rpow_natCast,
    ←Real.rpow_add (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (overlap_exponent hi hi' ha.le ht)

theorem power_thin_twice (hΔ : 2 ≤ Δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 2*critical n Δ →
      p^((Δ+1).choose 2) ≤ fade n Δ ∧
      (n:ℝ)^(Δ-1) * p^((Δ+1).choose 2) ≤ fade n Δ := by
  let b := (Δ+1).choose 2
  have hb : 0 < b := Nat.choose_pos (by omega)
  let a := (1/2:ℝ) / b
  have ha : 0 < a := by unfold a;positivity
  have hb' : a*b = 1/2 := div_mul_cancel₀ _ (by positivity)
  have hd : decay (Δ+1) ≤ 1/2 := by
    rw [decay,div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) Δ]
  filter_upwards [root_upper hΔ ha (by norm_num : (0:ℝ) ≤ 2),
    eventually_gt_atTop (0:ℕ)] with n hh hn
  intro p hp hp'
  rw [Real.rpow_add (by positivity)] at hh
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : (n:ℝ)^(Δ-1) * p^b ≤ fade n Δ := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hp'.trans hh) b)
      (by positivity)).trans ?_
    rw [mul_pow]
    change (n:ℝ)^(Δ-1) * (rate n (exponent (Δ+1))^b * ((n:ℝ)^a)^b) ≤ _
    rw [rate_pow hn,←Real.rpow_mul_natCast (by positivity),hb',
      ←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_neg (by positivity),
      ←Real.rpow_add (by positivity),←Real.rpow_add (by positivity),
      Nat.cast_sub (by omega : 1 ≤ Δ),Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  exact ⟨le_trans (le_mul_of_one_le_left (pow_nonneg hp _) (one_le_pow₀ h)) hx,hx⟩

def window (n Δ : ℕ) (x : ℝ) :=
  ((Real.log n + x) / ((n-1).choose Δ : ℝ)) ^ (((Δ+1).choose 2:ℝ)⁻¹)

theorem window_bounds (hΔ : 2 ≤ Δ) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ window n Δ x ∧ window n Δ x ≤ 2*critical n Δ ∧
      window n Δ x ≤ 1 ∧ exposure n Δ (window n Δ x) = Real.log n + x := by
  let b := (Δ+1).choose 2
  have hb : 0 < b := Nat.choose_pos (by omega)
  have h₂ : (2:ℝ) ≤ 2^b := le_self_pow₀ (by norm_num) hb.ne'
  have h₃ := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₃.eventually (eventually_ge_atTop |x|),
    eventually_ge_atTop (Δ+1), power_thin_twice hΔ,
    (fade_zero Δ).eventually_le_const (by norm_num : (0:ℝ) < 1)] with n h hn hy hz
  change |x| ≤ Real.log n at h
  have hh := (abs_le.mp h)
  have he : 0 < (n-1).choose Δ := Nat.choose_pos (by omega)
  have hx : 0 ≤ (Real.log n+x)/((n-1).choose Δ:ℝ) := div_nonneg (by linarith) (by positivity)
  have ha : 0 ≤ window n Δ x := Real.rpow_nonneg hx _
  have h0 : window n Δ x ^ b = (Real.log n+x)/((n-1).choose Δ:ℝ) :=
    Real.rpow_inv_natCast_pow hx hb.ne'
  have h₁ : window n Δ x ≤ 2*critical n Δ := by
    apply (pow_le_pow_iff_left₀ ha (mul_nonneg (by norm_num) (crit_nn (by omega) _)) hb.ne').mp
    rw [h0,mul_pow,crit_pow (by omega) hΔ,meanUnit,←mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by nlinarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))])
      (by positivity)
  have hu : window n Δ x ≤ 1 := by
    refine (pow_le_pow_iff_left₀ ha zero_le_one hb.ne').mp ?_
    rw [one_pow]
    exact (hy _ ha h₁).1.trans hz
  refine ⟨ha,h₁,hu,?_⟩
  unfold exposure
  rw [h0, mul_div_cancel₀ _ (by positivity)]


end
end Flagship.Containers.Routing.Universality.Pivot

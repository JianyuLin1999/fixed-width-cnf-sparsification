import BarrierDense

/-!
# Size and density for a component at large scale
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem auxiliary_small (hz : 64 ≤ z) (hp' : p ≤ 1) (ha : 0 < a) (hs : 4*a ≤ p)
    (hn : a*n = z^2*k) (hk : 1 ≤ k) (s : ℕ) :
    16*countAux k s p z ≤ n := by
  have hz' : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hp : 0 < p := by linarith
  have hl : 16*Real.log (target k s z) ≤ n*(p/2)-16*(p/2) := by
    have ht : ((2*(k-1-s):ℕ):ℝ) ≤ 2*k := by exact_mod_cast (show 2*(k-1-s) ≤ 2*k by omega)
    have hu := Real.log_nonneg hz'
    have hv : 16*(11+2*(z-1))+32 ≤ 2*z^2 := by nlinarith
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₁ : (16:ℝ)*k ≤ n := by
      by_contra! hy
      have h₁ := mul_lt_mul_of_pos_left hy ha
      have h₂ : (16:ℝ) ≤ z^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) k)]
    have h₁ : (16:ℝ)*a ≤ 16*k := by linarith
    rw [target,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0<(12:ℝ) by norm_num))
      (Nat.cast_nonneg (α:=ℝ) k)
    linarith [mul_le_mul_of_nonneg_right ht hu,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz₀) (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right hs (by linarith : (0:ℝ) ≤ n-16)]
  have he : 1 ≤ target k s z := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hz')
  have h₃ := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg he) (by linarith : 0 ≤ p/2))
  change (countAux k s p z:ℝ) < _ at h₃
  have h₄ := (le_div_iff₀ (by linarith : 0 < p/2)).mp
    (by linarith : (countAux k s p z:ℝ)-1 ≤ Real.log (target k s z)/(p/2))
  have h₅ : 16*(countAux k s p z:ℝ) ≤ n := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < p/2)).mp;linarith
  exact_mod_cast h₅

end
end Flagship.Containers.Routing.RatioBound.Barrier

import BarrierFailure

/-!
# Choosing an auxiliary block with at most as many points as the core
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def target (k s : ℕ) (z : ℝ) := (12:ℝ)^k * z^(2*(k-1-s))

def countAux (k s : ℕ) (p z : ℝ) :=
  ⌈Real.log (target k s z)/(p/2)⌉₊

theorem control_exp (hz : 4 ≤ z) (hs : 4*a ≤ p)
    (hn : a*n = z^2*k) (s : ℕ) :
    Real.log (target k s z) ≤ n*(p/2) := by
  have hz' : 0 < z := by linarith
  have ht : ((2*(k-1-s):ℕ):ℝ) ≤ 2*k := by exact_mod_cast (show 2*(k-1-s) ≤ 2*k by omega)
  have hu : (0:ℝ) ≤ Real.log z := Real.log_nonneg (by linarith)
  have hv : (11:ℝ) + 2*(z-1) ≤ 2*z^2 := by nlinarith
  rw [target,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right ht hu,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show (0:ℝ)<12 by norm_num))
      (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz')
      (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)]

theorem auxiliary_size (hz : 4 ≤ z) (ha : 0 < a) (hs : 4*a ≤ p)
    (hn : a*n = z^2*k) (s : ℕ) : countAux k s p z ≤ n := by
  rw [countAux,Nat.ceil_le,div_le_iff₀ (by linarith)]
  exact control_exp hz hs hn s

theorem auxiliary_min (hz : 1 ≤ z) (hp : 0 < p) (k s : ℕ) :
    (12:ℝ)^k * z^(2*(k-1-s)) ≤ Real.exp (countAux k s p z * (p/2)) := by
  change target k s z ≤ _
  rw [←Real.log_le_iff_le_exp (by unfold target;positivity),
    ←div_le_iff₀ (by linarith : 0 < p/2)]
  exact Nat.le_ceil _

end
end Flagship.Containers.Routing.RatioBound.Barrier

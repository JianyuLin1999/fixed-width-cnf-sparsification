import BarrierRule

/-!
# How far a single successful transition can go
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}

structure Transition (n k s : ℕ) (p q t a M : ℝ) : Prop where
  down : s < k
  half : k ≤ 2*s
  hp : 0 < p
  hu : p ≤ 1
  ht : 3*p/4 ≤ t
  top : t ≤ p
  hq : 0 < q
  ha : q ≤ a
  time : 4*a ≤ p
  cap : 2*q*n ≤ M
  ok : Rule n k s p t a q M

theorem elementary (hb : 1 ≤ b) :
    Real.log (8192*b) ≤ 11*b := by
  have hb' : 0 < b := by linarith
  rw [Real.log_mul (by norm_num) hb'.ne',show (8192:ℝ)=2^13 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos hb']

theorem accumulated (hz : 1 ≤ z) (hb : 1 ≤ b) (hi : (2:ℝ)^j ≤ z^4)
    (hc : z^m ≤ (8192*b)^k) : (j:ℝ)*m ≤ 88*k*b := by
  have h₀ : 0 < z := by linarith
  have h₁ := Real.log_le_log (by positivity) hi
  have h₂ := Real.log_le_log (by positivity) hc
  rw [Real.log_pow,Real.log_pow] at h₁ h₂
  push_cast at h₁
  have hh : (j:ℝ) ≤ 8*Real.log z := by
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) j),
      Nat.cast_nonneg (α:=ℝ) j]
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left (elementary hb) (Nat.cast_nonneg (α:=ℝ) k)]

theorem scale_from_size (hk : 0 < k) (hh : k ≤ 4*2^i) (hd : (2:ℝ)^l ≤ q*n)
    (ha : q ≤ a) (hj : 6 ≤ l-i) :
    ∃ z : ℝ, 4 ≤ z ∧ a*n = z^2*k ∧ 2*k ≤ q*n ∧ (2:ℝ)^(l-i) ≤ z^4 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hk₁ : (k:ℝ) ≤ 4*2^i := by exact_mod_cast hh
  have hg : (2:ℝ)^(l-i) * k ≤ 4*(q*n) := by
    have h := mul_le_mul_of_nonneg_left hk₁ (by positivity : 0 ≤ (2:ℝ)^(l-i))
    rw [mul_left_comm,←pow_add,Nat.sub_add_cancel (by omega)] at h
    linarith
  have h₁ : (64:ℝ) ≤ 2^(l-i) := (by norm_num : (64:ℝ) ≤ 2^6).trans
    (pow_le_pow_right₀ (by norm_num) hj)
  have h₂ := mul_le_mul_of_nonneg_right h₁ hk'.le
  let z := Real.sqrt (a*n/k)
  have h₃ : (16:ℝ) ≤ a*n/k := by
    rw [le_div_iff₀ hk']
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
  have h₄ : z^2 = a*n/k := Real.sq_sqrt (by linarith)
  have h₅ : a*n = z^2*k := by rw [h₄,div_mul_cancel₀ _ hk'.ne']
  refine ⟨z,?_,h₅,by linarith,?_⟩
  · nlinarith [show 0 ≤ z from Real.sqrt_nonneg _]
  · have hv : (2:ℝ)^(l-i) ≤ 4*z^2 := by
      apply (mul_le_mul_iff_left₀ hk').mp
      linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) n)]
    exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ z^2 by linarith) (sq_nonneg z)])

end
end Flagship.Containers.Routing.RatioBound.Barrier

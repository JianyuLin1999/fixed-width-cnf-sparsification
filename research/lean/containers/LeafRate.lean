import LeafScaleTest

/-!
# The optimized sufficient condition still costs at least linear rank
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

theorem small_rate (hr : 2 ≤ r) (hk : 0 < k)
    (hd : 0 < d) (hb : 0 < b) (hd' : d ≤ 1/2) (hu : UniformSupply r k b d) :
    (r:ℝ) ≤ 16*d^2*b*k := by
  have he := scale hd hu (show 0 < r by omega) le_rfl
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hs : ((2+s:ℕ) : ℝ) ≤ 2*(2:ℝ)^s := by
    have h : (s:ℝ)+1 ≤ (2:ℝ)^s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
    push_cast
    linarith
  have hp : (2:ℝ)^s*d^s ≤ 1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (by positivity) (by linarith)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ _ := hs
    _ ≤ (2*(2:ℝ)^s)*(8*b*d^(2+s)) := le_mul_of_one_le_right (by positivity) he
    _ = (16*d^2*b)*((2:ℝ)^s*d^s) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hp.trans hk') (by positivity)

theorem price_floor (hr : 2 ≤ r) (hk : 0 < k)
    (hd : 0 < d) (hb : 0 < b) (hu : UniformSupply r k b d) :
    (r:ℝ) ≤ 256*d^2*b*k := by
  rcases le_total d (1/2) with h|h
  · apply (small_rate hr hk hd hb h hu).trans
    linarith [show 0 ≤ d^2*b*k by positivity]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have ht := linear hb hd hu
  have h₁ := scale hd hu (show 0 < 1 by norm_num) (by omega)
  rw [pow_one] at h₁
  have hx : 2*(1+8*d*b) ≤ 64*d^2*b := by
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ d*b by positivity)]
  have hk' : (k:ℝ)+1 ≤ 2*k := by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h₂ := mul_le_mul hx hk' (show 0 ≤ (k:ℝ)+1 by positivity)
    (show 0 ≤ 64*d^2*b by positivity)
  push_cast
  linarith

theorem multiplier_floor (hr : 2 ≤ r) (hk : 0 < k)
    (hd : 0 < d) (hb : 0 < b) (hu : UniformSupply r k b d) :
    131072*(r:ℝ) ≤ 2*(4096*d*b)*rate d k := by
  unfold rate
  linarith [price_floor hr hk hd hb hu]

end
end Flagship.Containers.Routing.Leaves

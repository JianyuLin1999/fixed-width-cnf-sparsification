import LinkBalance

/-!
# Summable cost with a quadratic number of rounds in the binary logarithm
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def rateStep (j : ℕ) : ℝ := 1 + 1/(2*j:ℝ)
def drops (k j : ℕ) : ℕ := max 1 (k/j)
def total (k : ℕ) : ℝ := 8 * (1 - (1/2:ℝ)^k)

theorem step_pos (j : ℕ) : 0 < rateStep j := by unfold rateStep; positivity

theorem total_nn (k : ℕ) : 0 ≤ total k := by
  unfold total
  have h : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem drop_ok (hk : 0 < k) (hj : 2 ≤ j) :
    ∃ s, s < k ∧ (k-s = 1 ∨ k-s ≤ s) ∧ k-s = drops k j ∧
      (s:ℝ)*rateStep j ≤ k := by
  let u := drops k j
  have hp : 0 < j := by omega
  have hu : 0 < u := by unfold u drops;omega
  have hv : u ≤ k := max_le hk (Nat.div_le_self _ _)
  have he : k - (k-u) = u := by omega
  have hm : k/j ≤ u := le_max_right _ _
  have h₁ : k ≤ 2*j*u := by
    have h := Nat.lt_mul_div_succ k hp
    have h' := Nat.mul_le_mul_left j (show k/j+1 ≤ 2*u by omega)
    nlinarith
  refine ⟨k-u,by omega,?_,he,?_⟩
  · rw [he]
    by_cases ht : u = 1
    · exact Or.inl ht
    have h : u = k/j := by unfold u drops at *;omega
    have h₂ := Nat.mul_le_mul_left u hj
    have h₃ := (Nat.le_div_iff_mul_le hp).mp h.le
    right
    omega
  · have hn : (k:ℝ) ≤ 2*(j:ℝ)*u := by exact_mod_cast h₁
    rw [Nat.cast_sub hv,rateStep]
    have hj' : 0 < (j:ℝ) := by positivity
    field_simp
    nlinarith [show 0 ≤ (u:ℝ) by positivity]

theorem fee_small (hr : r ≤ 2^j) (hd : k-s = drops k j) :
    feeCount r (k-s) ≤ 2^k := by
  rw [feeCount]
  split
  · exact Nat.one_le_two_pow
  next he =>
    have hm : k-s = k/j := by unfold drops at hd;omega
    have hh : j * (k/j) ≤ k := Nat.mul_div_le _ _
    rw [hm]
    refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hr _).trans ?_)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) hh

theorem factor_small (hr : r ≤ 2^j) (hs : s < k) (hv : k-s = 1 ∨ k-s ≤ s)
    (hd : k-s = drops k j) : factor r k s ≤ 8*(1/2:ℝ)^k := by
  have hh : 3*k ≤ 3+8*s := by omega
  have h₁ : (feeCount r (k-s) : ℝ) ≤ 2^k := by exact_mod_cast fee_small hr hd
  unfold factor
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)^k * (1/256:ℝ)^s)).trans ?_
  rw [show (256:ℝ) = 2^8 by norm_num,one_div,inv_pow,←pow_mul,
    show (8:ℝ) = 2^3 by norm_num,one_div,inv_pow]
  have h₀ : (2:ℝ)^(3*k) ≤ 2^(3+8*s) := pow_le_pow_right₀ (by norm_num) hh
  rw [mul_comm 3 k, pow_mul, pow_add] at h₀
  field_simp
  nlinarith

end
end Flagship.Containers.Routing

import PivotLoss

/-!
# A common summable allowance for all remainder sizes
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


def room (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem room_pos (j : ℕ) : 0 < room j := by unfold room;positivity

theorem scale_square (n : ℕ) : n^2 ≤ 2^Universality.scale n := by
  refine (Nat.pow_le_pow_left (Nat.lt_log2_self (n := n)).le 2).trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold Universality.scale;omega)

theorem uniform_bound (hm : 0 < m) (hj : 4 ≤ j) (hp : 0 < p)
    (hn : (pairs m).card ≤ 2^j) (hd : ((Δ+1:ℕ):ℝ) ≤ ω)
    (hs : 32*j ≤ ω^2) (P : Host m → Prop) :
    (family m Δ P).card * Real.exp (-(p*m/(4*(p/ω^6)))) ≤ room j := by
  have h₁ := scale_exponent (show 1 ≤ Δ+1 by omega) hj hd hs
  have h₂ : (1:ℝ) ≤ ω := le_trans (by exact_mod_cast (show 1 ≤ Δ+1 by omega)) hd
  have h₃ : 0 < ω := by linarith
  have h₄ : ω^5 ≤ ω^6 := pow_le_pow_right₀ h₂ (by decide)
  have h₅ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₆ : (j:ℝ) ≤ (j:ℝ)*m := le_mul_of_one_le_right (by positivity) h₅
  have hb : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hc : ((family m Δ P).card:ℝ) ≤ (2:ℝ)^(2*j*(m*Δ)) := by
    exact_mod_cast family_count hn (by omega) P Δ
  change _ ≤ (1/2:ℝ)^j
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  rw [mul_right_comm,←pow_zero (Real.exp 1)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hc le_rfl (by positivity) (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [←pow_add]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb _)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast at h₁ ⊢
  rw [show p*(m:ℝ)/(4*(p/ω^6)) = m*ω^6/4 by field_simp]
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m),mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) m)]

end
end Flagship.Containers.Routing.Universality.Pivot

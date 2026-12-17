import HeredityClip

/-!
# Size allowances and budget for one step
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


theorem space (hM : 1024 ≤ M) (hk : (k:ℝ) ≤ M) (hj : (j:ℝ) ≤ M)
    (hz : M^4 = 2^j) :
    64*(M+4*k*j) ≤ 2^j ∧
    32*(k+1:ℝ)*(M+4*k*j+1) ≤ 2^j ∧ 32 ≤ (2:ℝ)^j ∧ 4*M ≤ 2^j := by
  have hp : 1 ≤ M := by linarith
  have hm : 0 ≤ M := by linarith
  have hh : M ≤ M^2 := le_self_pow₀ hp (by decide)
  have h₁ : M + 4*k*j + 1 ≤ 6*M^2 := by
    have h₂ : (k:ℝ)*j ≤ M*M := by gcongr
    linarith
  have h₂ : 384*M^3 ≤ M^4 := by
    nlinarith [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M^3)]
  have h₃ : M^2 ≤ M^3 := pow_le_pow_right₀ hp (by decide)
  rw [←hz]
  refine ⟨by linarith,?_,by linarith,by linarith⟩
  refine (mul_le_mul (show 32*(k+1:ℝ) ≤ 64*M by linarith) h₁
    (by positivity) (by positivity)).trans ?_
  linarith

def allowance (M : ℝ) (i : ℕ) := 3+(i:ℝ)/M

theorem allowance_range (hm : 0 < M) (hi : (i:ℝ) ≤ M) :
    3 ≤ allowance M i ∧ allowance M i ≤ 4 := by
  unfold allowance
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(div_le_one hm).mpr hi]⟩

theorem raise (M : ℝ) (i : ℕ) : allowance M (i+1) = allowance M i + 1/M := by
  unfold allowance;rw [Nat.cast_succ,add_div,add_assoc]

theorem room (hm : 0 < M) (hi : (i:ℝ) ≤ M) (hp : 0 < p) (ht : p/2 ≤ t)
    (hq : 0 ≤ q) (hk : j ≤ k) (hz : 4*M ≤ 2^j) :
    (1/2:ℝ)^k * (q/t) + allowance M i*(q/p)*(1+1/(8*2^j)) ≤
      allowance M (i+1)*(q/p) := by
  have hn : 0 < t := by linarith
  have h₁ : 4*M ≤ 2^k := hz.trans (pow_le_pow_right₀ (by norm_num) hk)
  have h₂ : (1/2:ℝ)^k*(q/t) ≤ (1/(2*M))*(q/p) := by
    rw [one_div,inv_pow,←one_div]
    have h₃ : p*(2*M) ≤ t*2^k := by
      linarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M),
        mul_le_mul_of_nonneg_left h₁ hn.le]
    rw [←mul_div_mul_comm,←mul_div_mul_comm,mul_comm ((2:ℝ)^k),mul_comm (2*M)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h₃
  have h₄ : allowance M i * (1/(8*2^j)) ≤ 1/(2*M) := by
    have hb := (allowance_range hm hi).2
    field_simp
    linarith [mul_le_mul_of_nonneg_right hb hm.le]
  rw [raise]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ q/p)
  rw [show 1/M = 1/(2*M) + 1/(2*M) by field_simp;ring]
  linarith

end
end Flagship.Containers.Routing.Sprinkle.Heredity

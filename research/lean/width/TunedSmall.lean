import TunedBarrier

/-!
# The upper price at very small rates
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


theorem inverse_repr (hk : 0 < k) {z : ℝ} (hz : 0 < z) (he : 0 < ε)
    (he' : ε ≤ inversePower k z) :
    ∃ x : ℝ, z ≤ x ∧ ε = inversePower k x := by
  let x := (1/ε)^((k:ℝ)⁻¹)
  have h : x^k = 1 / ε := Real.rpow_inv_natCast_pow (by positivity) hk.ne'
  have hp : 0 < x := by unfold x;positivity
  have h₁ : ε = inversePower k x := by rw [inversePower,h,one_div_one_div]
  refine ⟨x,le_of_pow_le_pow_left₀ hk.ne' hp.le ?_,h₁⟩
  rw [h₁] at he'
  exact (one_div_le_one_div (pow_pos hp k) (pow_pos hz k)).mp he'

theorem log_tangent {z x : ℝ} (hz : 0 < z) (h : z ≤ x) :
    z * Real.log x ≤ z * Real.log z + x := by
  have hx := hz.trans_le h
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hz)
  rw [Real.log_div hx.ne' hz.ne'] at hh
  have h' := mul_le_mul_of_nonneg_right hh hz.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hz.ne'] at h'
  linarith only [h',hz]

def ceilingScale (b : ℝ) (k : ℕ) := b*(k:ℝ)^2*Real.log k

theorem ceiling_price {x b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hl : 1 ≤ Real.log k)
    (hb' : Real.log b ≤ Real.log k) (hx : ceilingScale b k ≤ x) :
    b*k*logarithm (inversePower k x) ≤ 6*x := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hl' : 0 < Real.log k := by linarith
  let z := ceilingScale b k
  have hz : 0 < z := by unfold z ceilingScale; positivity
  have hx' : 0 < x := hz.trans_le hx
  have h₁ : Real.log z ≤ 4*Real.log k := by
    unfold z ceilingScale
    rw [Real.log_mul (by positivity) hl'.ne',Real.log_mul hb.ne' (by positivity),Real.log_pow]
    push_cast
    linarith only [hb',Real.log_le_sub_one_of_pos hl']
  have h₂ : z * Real.log x ≤ 5*x*Real.log k := by
    have ht := log_tangent hz hx
    linarith only [ht,mul_le_mul_of_nonneg_left h₁ hz.le,
      mul_le_mul_of_nonneg_right hx hl'.le,mul_le_mul_of_nonneg_left hl hx'.le]
  have h₃ : b*(k:ℝ)^2*Real.log x ≤ 5*x := by
    apply le_of_mul_le_mul_right _ hl'
    unfold z ceilingScale at h₂
    linarith only [h₂]
  have h₄ : b*k ≤ x := by
    refine le_trans ?_ hx
    unfold ceilingScale
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hl)
    nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ (k:ℝ))
      (by positivity : 0 ≤ b*k)]
  rw [logarithm,inversePower,one_div,div_inv_eq_mul,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
    Real.log 2 ≤ 1) (by positivity : 0 ≤ b*k)]

end
end Flagship.Tuned

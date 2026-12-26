import LogRankWeighted
import SpectrumUnitLower

/-!
# A necessary condition tested at just one unit of price
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

open Precision Precision.Spectrum

theorem transversal (hr : 1 ≤ r) (ht : 0 < t) (strict : Bool) :
    r * exp (-t) / (1+r*exp (-t)) ≤ worst r 1 t strict := by
  have h : 1-(1-exp (-t))^r ≤ worst r 1 t strict := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simpa only [mul_one,pow_succ',Nat.succ_eq_add_one] using
      box_lower ht (by norm_num : (0:ℝ) ≤ 1) le_rfl i strict
  have hb : 0 ≤ 1-exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hu : 1-exp (-t) ≤ exp (-exp (-t)) := by linarith [add_one_le_exp (-exp (-t))]
  have hc := pow_le_pow_left₀ hb hu r
  rw [←exp_nat_mul,mul_neg,exp_neg (r*exp (-t))] at hc
  have hd := inv_anti₀ (by positivity : (0:ℝ) < 1+r*exp (-t))
    (show 1+r*exp (-t) ≤ exp (r*exp (-t)) by linarith [add_one_le_exp (r*exp (-t))])
  refine le_trans ?_ h
  rw [show r * exp (-t) / (1+r*exp (-t)) = 1 - (1+r*exp (-t))⁻¹ by field_simp; ring]
  exact sub_le_sub_left (hc.trans hd) 1

theorem necessary (hr : 1 ≤ r) (ht : 0 < t) (strict : Bool)
    (hd : log 2 ≤ (1-δ)*t) (h : worst r 1 t strict ≤ exp (-((1-δ)*t))) :
    log r ≤ δ*t + log 2 := by
  have hh := (transversal hr ht strict).trans h
  have hp : exp (-((1-δ)*t)) ≤ 1/2 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp hd)
  rw [div_le_iff₀ (by positivity)] at hh
  have hv : 0 < (r:ℝ) := by exact_mod_cast hr
  have hg : r*exp (-t) ≤ 2*exp (-((1-δ)*t)) := by
    linarith [mul_le_mul_of_nonneg_right hp (mul_pos hv (exp_pos (-t))).le]
  have he := log_le_log (by positivity) hg
  rw [log_mul hv.ne' (exp_pos _).ne',log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_exp] at he
  linarith

end
end Flagship.Containers.Routing.Erasure

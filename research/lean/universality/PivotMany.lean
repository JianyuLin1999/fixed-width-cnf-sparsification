import PivotLowerError

/-!
# Divergence of the expected number of uncovered vertices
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


theorem many_missing (hn : 0 < n) (he : 0 < ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h₁ : p^((Δ+1).choose 2) ≤ ε/4) (hr : p^((Δ+1).choose 2) ≤ 1/2)
    (hb : overlapsBounded n (Δ+1) p (fade n Δ))
    (h₂ : exposure n Δ p ≤ (1-ε)*Real.log n) :
    (n:ℝ)^(ε/2) ≤ averageMissed n Δ p := by
  refine le_trans ?_ (average_low hp hp' (rate_pos hn _).le hb hr)
  have h : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h' : 0 < (n:ℝ) := by positivity
  have h₃ : exposure n Δ p ≤ Real.log n := by nlinarith
  have h₄ : 0 ≤ exposure n Δ p := by unfold exposure;positivity
  rw [Real.rpow_def_of_pos h',low]
  conv_rhs => lhs; rw [←Real.exp_log h']
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul h₁ h₃ h₄ (by positivity)]

def lowerError (n Δ : ℕ) (ε : ℝ) :=
  4 * (rate n (ε/2) + (Real.exp (correction n Δ)-1))

theorem lower_error_vanish (he : 0 < ε) (Δ : ℕ) :
    Tendsto (fun n => lowerError n Δ ε) atTop (𝓝 0) := by
  have ha := rate_vanish (show 0 < ε/2 by positivity)
  have hb := ((correction_zero Δ).rexp).sub_const 1
  simpa only [lowerError,Real.exp_zero,sub_self,add_zero,mul_zero] using (ha.add hb).const_mul 4

theorem lower_finite (hn : Δ+1 ≤ n) (hΔ : 2 ≤ Δ)
    (he : 0 < ε) (he' : ε < 1)
    (hp : 0 ≤ p) (hu : p ≤ 1) (hp' : p ≤ (1-ε)*critical n Δ)
    (hb : overlapsBounded n (Δ+1) p (fade n Δ))
    (h₁ : p^((Δ+1).choose 2) ≤ fade n Δ)
    (h₂ : (n:ℝ)^(Δ-1) * p^((Δ+1).choose 2) ≤ fade n Δ)
    (h₃ : fade n Δ ≤ ε/4) (h₄ : overlapError n Δ ≤ 1)
    (h₅ : 2*(Δ:ℝ) ≤ (n:ℝ)^(ε/2)) : degreeSuccess n Δ p ≤ lowerError n Δ ε := by
  have h : 0 < n := by omega
  have hx := exposure_bound hn hΔ he he' hp hp'
  have ht : p^((Δ+1).choose 2) ≤ 1/2 := by linarith
  have hh := many_missing h he hp hu (h₁.trans h₃) ht hb hx
  have hl : 0 < (n:ℝ)^(ε/2) := by positivity
  refine (obstruction hp hu (h₅.trans hh) (hl.trans_le hh)
    (second_bound hΔ hp hu (rate_pos h _).le hb h₄ ht)).trans ?_
  have hd := correction_ge h hp h₁ h₂ (hx.trans (by
    linarith [mul_nonneg he.le (Real.log_nonneg (by exact_mod_cast h : (1:ℝ) ≤ n))]))
  conv_rhs => rw [lowerError,rate,Real.rpow_neg (by positivity)]
  exact mul_le_mul_of_nonneg_left (add_le_add (inv_anti₀ hl hh)
    (sub_le_sub (Real.exp_le_exp.mpr hd) le_rfl)) (by norm_num)

end
end Flagship.Containers.Routing.Universality.Pivot

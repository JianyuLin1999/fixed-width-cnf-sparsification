import ConfidenceNumbers

/-!
# Rank schedule and geometric error terms
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def batch (h : ℕ) := 4 * Real.exp (4*h/2^h)
def burden (h : ℕ) : ℝ := 2*h + 13 - (12*(h:ℝ)+32)/2^h

theorem batch_bounds (hh : 5 ≤ h) :
    4 ≤ batch h ∧ batch h ≤ 15/2 ∧ batch h / 2 ≤ 2 + 12*(h:ℝ)/2^h := by
  have hu := (radius hh).2
  have h₀ : 0 ≤ 4*(h:ℝ)/2^h := by positivity
  unfold batch
  refine ⟨by linarith [Real.one_le_exp h₀],by linarith [(Real.exp_le_exp.mpr hu).trans exp_five],?_⟩
  rw [show 12*(h:ℝ)/2^h=3*(4*h/2^h) by ring]
  linarith [chord h₀ hu]

theorem burden_difference (hh : 5 ≤ h) :
    burden h - burden (h-1) = 2 + (12*(h:ℝ)+8)/2^h := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  simp only [Nat.succ_sub_one,burden,pow_succ,Nat.cast_succ]
  field_simp
  ring

theorem burden_lower (hh : 4 ≤ h) : 16 ≤ burden h := by
  induction h,hh using Nat.le_induction with
  | base => norm_num [burden]
  | succ h hh hi =>
    have hb := burden_difference (h:=h+1) (by omega)
    rw [Nat.add_sub_cancel] at hb
    have hv : 0 ≤ (12*((h+1:ℕ):ℝ)+8)/2^(h+1) := by positivity
    linarith

theorem power_cost (hh : 5 ≤ h) :
    (2:ℝ)^(2^h) / (batch h)^(2^(h-1)+1) = Real.exp (-(2*h)) / batch h := by
  have hc : 2^h = 2^(h-1) + (2^(h-1):ℕ) := by
    cases h
    · omega
    simp [pow_succ,mul_two]
  have hc' : (2:ℝ)^h = 2^(h-1)+2^(h-1) := by exact_mod_cast hc
  have he : ((2^(h-1):ℕ):ℝ)*(4*h/2^h) = 2*h := by
    push_cast
    field_simp
    rw [hc']
    ring
  rw [pow_succ (batch h),←div_div]
  congr 1
  unfold batch
  rw [mul_pow,←Real.exp_nat_mul,he,hc,pow_add,←mul_pow,show (2:ℝ)*2=4 by norm_num,
      Real.exp_neg]
  field_simp

end
end Flagship.Containers.Routing.Precision

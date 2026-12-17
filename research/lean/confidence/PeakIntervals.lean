import PeakMatch

/-!
# A dyadic schedule with a polynomial time horizon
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
variable {γ ρ θ ξ η ζ μ σ : ℝ}

def horizonCut (h : ℕ) : ℝ := Real.exp (40*h)
def offset : ℝ := excess 12 1 (horizonCut 12) + 16

theorem span (hh : 12 ≤ h) : 128*(h:ℝ)/2^h ≤ 5/8 := by
  rw [div_le_iff₀ (by positivity)]
  induction h,hh using Nat.le_induction with
  | base => norm_num
  | succ h hh hi =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show (12:ℝ) ≤ h by exact_mod_cast hh]

def interval (h : ℕ) := 4 * Real.exp (128*h/2^h)
def margin (h : ℕ) : ℝ := 4*h + offset - (768*(h:ℝ)+1544)/2^h

theorem interval_bounds (hh : 12 ≤ h) :
    4 ≤ interval h ∧ interval h ≤ 15/2 ∧ interval h ≤ 4 + 768*(h:ℝ)/2^h := by
  have hu := span hh
  have h₀ : 0 ≤ 128*(h:ℝ)/2^h := by positivity
  unfold interval
  refine ⟨by linarith [Real.one_le_exp h₀],by linarith [(Real.exp_le_exp.mpr hu).trans exp_five],?_⟩
  rw [show 768*(h:ℝ)/2^h=6*(128*h/2^h) by ring]
  linarith [chord h₀ hu]

theorem margin_difference (hh : 12 ≤ h) :
    margin h - margin (h-1) = 4 + (768*(h:ℝ)+8)/2^h := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  simp only [Nat.succ_sub_one,margin,pow_succ,Nat.cast_succ]
  field_simp
  ring

theorem interval_bill (hh : 12 ≤ h) :
    (2:ℝ)^(2^h) / (interval h)^(2^(h-1)+1) = Real.exp (-(64*h)) / interval h := by
  have hc : 2^h = 2^(h-1) + (2^(h-1):ℕ) := by
    cases h
    · omega
    simp [pow_succ,mul_two]
  have hc' : (2:ℝ)^h = 2^(h-1)+2^(h-1) := by exact_mod_cast hc
  have he : ((2^(h-1):ℕ):ℝ)*(128*h/2^h) = 64*h := by
    push_cast
    field_simp
    rw [hc']
    ring
  rw [pow_succ (interval h),←div_div]
  congr 1
  unfold interval
  rw [mul_pow,←Real.exp_nat_mul,he,hc,pow_add,←mul_pow,show (2:ℝ)*2=4 by norm_num,
      Real.exp_neg]
  field_simp

end
end Flagship.Containers.Routing.Precision

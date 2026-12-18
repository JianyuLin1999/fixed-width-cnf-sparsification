import OverlapArray
import OverlapMass

/-!
# An explicit number of rows with the required coverage
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

theorem union_threshold {M U : ℕ} (hu : U ≤ M) (hm : 0 < M)
    (hz : (M:ℝ) ≤ Real.exp L) (hn : L < n * ((U:ℝ)/M)) :
    M*(M-U)^n < M^n := by
  have hm' : (0:ℝ) < M := by positivity
  have hn' : (0:ℝ) ≤ (M:ℝ)-U := sub_nonneg.mpr (by exact_mod_cast hu)
  have hd : ((M:ℝ)-U)/M ≤ Real.exp (-(U/(M:ℝ))) := by
    rw [sub_div,div_self hm'.ne',sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have hr : (M:ℝ) * (((M:ℝ)-U)/M)^n < 1 := by
    refine lt_of_le_of_lt (mul_le_mul hz (pow_le_pow_left₀ (by positivity) hd n)
      (by positivity) (Real.exp_pos _).le) ?_
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_lt_one_iff]
    linarith
  rw [div_pow, ←mul_div_assoc,div_lt_one (by positivity),←Nat.cast_sub hu] at hr
  exact_mod_cast hr

def rows (t b s : ℕ) :=
  ⌈((t:ℝ)*b+1) * ((b:ℝ)^t / sphere t b s)⌉₊

theorem enough (hb : 2 < b) (hs : s ≤ t) :
    b^t * (b^t-sphere t b s)^(rows t b s) < (b^t)^(rows t b s) := by
  have h₀ : (0:ℝ) < sphere t b s := by exact_mod_cast sphere_pos hb hs
  have h₁ : (b:ℝ)^t ≤ Real.exp ((t:ℝ)*b) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b:ℝ)]) t
  apply union_threshold (sphere_le hb s t) (by positivity) (by simpa using h₁)
  rw [Nat.cast_pow]
  have hc : ((t:ℝ)*b+1) * ((b:ℝ)^t / sphere t b s) ≤ rows t b s :=
    Nat.le_ceil _
  rw [←mul_div_assoc,div_le_iff₀ h₀] at hc
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [hc,show (0:ℝ) < (b:ℝ)^t by positivity]

theorem row_count (hb : 2 < b) (ht : 0 < t) (hs : s ≤ t) :
    (rows t b s:ℝ) ≤ (t*b+1)*((t:ℝ)+1)*scale t b s + 1 := by
  have h₀ : (0:ℝ) < sphere t b s := by exact_mod_cast sphere_pos hb hs
  have h := (div_le_iff₀ h₀).mpr (inverse_fraction hb ht hs)
  refine (Nat.ceil_lt_add_one (by positivity :
     (0:ℝ) ≤ ((t:ℝ)*b+1) * ((b:ℝ)^t / sphere t b s))).le.trans ?_
  rw [mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity)) _

end
end Flagship.Binary.Multiplicity

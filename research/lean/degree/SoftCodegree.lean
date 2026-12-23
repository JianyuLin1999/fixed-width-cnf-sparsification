import SoftMixed

/-!
# An unweighted bound on the codegree of long edges
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

/-- Maximum pair codegree on the edges longer than four times the parameter. -/
def Pairs (H : Graph V) (m : ℕ) : Prop :=
  ∀ P : Finset V, 2 ≤ P.card → (above (beyond H m) P).card ≤ m^(2*m)

def factor (m : ℕ) := 1 / Real.sqrt m

theorem factor_pos (hm : 0 < m) : 0 < factor m := by unfold factor;positivity

theorem factor_upper (hm : 0 < m) : factor m ≤ 1 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact (div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr h)

theorem square (hm : 0 < m) : (m:ℝ)*(factor m)^2 = 1 := by
  rw [factor,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem light_of_pairs (hm : 0 < m) (hd : Pairs H m) :
    Light (beyond H m) (factor m) := by
  intro P hp
  let K := above (beyond H m) P
  calc
    _ ≤ ∑ _E ∈ K, (factor m)^(4*m) := by
      refine sum_le_sum fun E he => ?_
      have hh : 4*m < E.card := (mem_filter.mp (mem_filter.mp he).1).2
      exact pow_le_pow_of_le_one (factor_pos hm).le (factor_upper hm) (by omega)
    _ ≤ ((m^(2*m):ℕ):ℝ)*(factor m)^(4*m) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd P hp)) (pow_nonneg (factor_pos hm).le _)
    _ = 1 := by
      rw [Nat.cast_pow,show 4*m = 2*(2*m) by omega,pow_mul (factor m),←mul_pow,square hm,one_pow]

theorem weighted_price (hb : Based H W) (hm : 0 < m)
    (hl : Light (beyond (trim H) m) (factor m)) (hq : 0 < q)
    (ht : 256*(m:ℝ)*q ≤ t) (ht' : t ≤ 1) :
    Pays H W q t (t/(4*q)) := by
  refine reduced hb hm hl (factor_pos hm) (factor_upper hm) hq ?_ ht ht'
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg (factor m))
  rw [show 256*(m:ℝ)*q*(factor m)^2 = 256*q*(m*(factor m)^2) by ring,square hm,mul_one] at h
  exact h

theorem price (hb : Based H W) (hm : 0 < m) (hd : Pairs (trim H) m) (hq : 0 < q)
    (ht : 256*(m:ℝ)*q ≤ t) (ht' : t ≤ 1) :
    Pays H W q t (t/(4*q)) :=
  weighted_price hb hm (light_of_pairs hm hd) hq ht ht'

end
end Flagship.Containers.Routing.Soft

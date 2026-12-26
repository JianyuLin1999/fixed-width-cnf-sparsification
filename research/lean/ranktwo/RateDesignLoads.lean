import RateDesignGraph

/-!
# Site masses and their sums on a class
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Edit
open Finset Function Fragments Profile Pivotal Real Gap
open scoped Classical
noncomputable section
namespace Design

variable {n m : ℕ} {W : ℝ}

def siteWeight (W : ℝ) (A : Finset (Site n m)) (x : Site n m) :=
  if x ∈ A then mass n m W x else 0

def load (W : ℝ) (A : Finset (Site n m)) (i : Fin n) :=
  ∑ x : Word n m, siteWeight W A (i,x)

theorem siteWeight_bound (hw : 0 ≤ W) (A : Finset (Site n m)) (x : Site n m) :
    |siteWeight W A x| ≤ W / (n * (m : ℝ)^n) := by
  unfold siteWeight mass
  split
  · exact le_of_eq (abs_of_nonneg (by positivity))
  · rw [abs_zero]; positivity

theorem load_bound (hm : 0 < m) (hw : 0 ≤ W) (A : Finset (Site n m)) (i : Fin n) :
    |load W A i| ≤ W / n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word n m, W / (n * (m : ℝ)^n) :=
      sum_le_sum fun _ _ => siteWeight_bound hw _ _
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      simp only [card_univ,Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      have hn := Fin.pos i
      field_simp

theorem sum_load (W : ℝ) (A : Finset (Site n m)) :
    ∑ i, load W A i = vol (mass n m W) A := by
  unfold load vol
  rw [←Fintype.sum_prod_type (fun x : Site n m => siteWeight W A x)]
  simp [siteWeight]

theorem total_mass (hn : 0 < n) (hm : 0 < m) (W : ℝ) :
    vol (mass n m W) univ = W := by
  simp only [vol,mass,sum_const,nsmul_eq_mul,card_univ,Site,Fintype.card_prod,
    Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  field_simp

end Design
end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Edit

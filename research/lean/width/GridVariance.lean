import RoleRoots
import LineSpectrum

/-! From polynomial evaluations to the restricted second moment. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Flagship.Grid
open Roots Spectrum
variable {K B : Type*} [Field K] {n k : ℕ}

def value (v : Vec K k) (x : K) : K := ∑ i, v i * x^(i:ℕ)

lemma value_add (v w : Vec K k) (x : K) :
    value (v+w) x = value v x + value w x := by
  simp [value, add_mul, sum_add_distrib]

lemma value_vec {p : K[X]} (h : p.natDegree < k) (x : K) :
    value (vec k p) x = p.eval x := by
  rw [eval_eq_sum_range' h]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x^i) k

lemma value_direction (e : Fin n → B ↪ K) (x : Fin n → B) (u z : K) :
    value (direction e x u) z = u * ∏ i, (z - e i (x i)) := by
  have h : (C u * Roots.roots e x).natDegree < n+1 := by
    apply Nat.lt_succ_of_le
    apply (natDegree_C_mul_le _ _).trans
    unfold Roots.roots
    apply (natDegree_prod_le _ _).trans
    simp
  rw [direction, value_vec h]
  simp [Roots.roots, eval_prod]

def readout (e : Fin n → B ↪ K) (x : Fin n → B) (v : Vec K (n+1)) : Fin n → K :=
  fun i => value v (e i (x i))

theorem unchanged (e : Fin n → B ↪ K) (x : Fin n → B) (u : K) (v : Vec K (n+1)) :
    readout e x (v + direction e x u) = readout e x v := by
  ext i
  unfold readout
  rw [value_add, value_direction, prod_eq_zero (mem_univ i) (sub_self _), mul_zero, add_zero]

variable [Fintype K] [Fintype B] [Nonempty B]

/-- Any binary test determined by the n graph evaluations. Its reference
mean is taken under *all* coefficient vectors, including the excluded half. -/
theorem grid_variance (e : Fin n → B ↪ K)
    (g : (Fin n → B) → Vec K (n+1) → ℝ)
    (binary : ∀ x v, g x v * g x v = g x v)
    (depends : ∀ x v w, readout e x v = readout e x w → g x v = g x w)
    (ρ : ℝ) (total : ∑ x, ∑ v, g x v = ρ * Fintype.card (Fin n → B) *
      Fintype.card (Vec K (n+1))) (R : Finset (Vec K (n+1)))
    (half : Fintype.card (Vec K (n+1)) = 2 * R.card) :
    ∑ v ∈ R, ((∑ x, g x v) / (Fintype.card (Fin n → B):ℝ) - ρ)^2 ≤
       2 * ((n:ℝ) / Fintype.card B) * ρ * R.card := by
  apply restricted_variance (direction e) _ (by positivity) _ g binary _ ρ total R half
  · intro χ hχ
    rw [div_mul_eq_mul_div]
    exact annihilation e χ hχ
  · exact fun x u v => depends x _ _ (unchanged e x u v)

end Flagship.Grid

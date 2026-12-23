import FragmentCover

/-!
# A finite product measure with unequal probabilities
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def weight (p : V → ℝ) (W X : Finset V) :=
  (∏ v ∈ X, p v) * ∏ v ∈ W \ X, (1 - p v)

def mean (W : Finset V) (p : V → ℝ) (g : Finset V → ℝ) :=
  ∑ X ∈ W.powerset, weight p W X * g X

def product (q : V → ℝ) (S : Finset V) := ∏ v ∈ S, q v

def Valid (p : V → ℝ) := ∀ v, 0 ≤ p v ∧ p v ≤ 1

theorem nonneg (hp : Valid p) (W X : Finset V) : 0 ≤ weight p W X :=
  mul_nonneg (prod_nonneg fun v _ => (hp v).1) (prod_nonneg fun v _ => sub_nonneg.mpr (hp v).2)

omit [DecidableEq V] in
theorem product_nn (hq : ∀ v, 0 ≤ q v) (S : Finset V) : 0 ≤ product q S :=
  prod_nonneg fun _ _ => hq _

theorem total (W : Finset V) (p : V → ℝ) :
    ∑ X ∈ W.powerset, weight p W X = 1 := by
  rw [show (∑ X ∈ W.powerset, weight p W X) =
      ∏ v ∈ W, (p v + (1 - p v)) from (prod_add ..).symm]
  simp

theorem below_mean (W : Finset V) (hp : Valid p) (g : Finset V → ℝ) :
    ∃ X ∈ W.powerset, g X ≤ mean W p g := by
  obtain ⟨X,hx,hm⟩ := W.powerset.exists_min_image g ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  refine ⟨X,hx,?_⟩
  have h := sum_le_sum (s:=W.powerset) (fun Y hy =>
    mul_le_mul_of_nonneg_left (hm Y hy) (nonneg hp W Y))
  rwa [←sum_mul,total,one_mul] at h

end
end Flagship.Containers.Routing.Rounding

import CellsErase

/-!
# A cost lower bound on a single row
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r t n d : ℕ} {q p a b : ℝ}

variable {f : Row B V} {R : J → Row B V}


def unitVal (q : ℝ) (S : Finset V) := q^(max S.card 2)
def cost (f : Row B V) (C : Graph V) (q : ℝ) := ∑ S ∈ localTests f C, unitVal q S

omit [DecidableEq B] in
theorem subset_cost (hq : 0 < q) (hs : A ⊆ localTests f C)
    (hu : ∀ S ∈ A, p ≤ unitVal q S) :
    A.card*p ≤ cost f C q := by
  rw [←nsmul_eq_mul,←sum_const]
  exact (sum_le_sum hu).trans (sum_le_sum_of_subset_of_nonneg hs
    (by intro _ _ _; unfold unitVal; positivity))

omit [DecidableEq B] in
theorem by_small (hq : 0 < q) (f : Row B V) (C : Graph V) :
    (smallTests f C).card*q^2 ≤ cost f C q := by
  apply subset_cost hq (filter_subset ..)
  intro S hS
  rw [unitVal,max_eq_right (mem_filter.mp hS).2]

omit [DecidableEq B] in
theorem by_long (hq : 0 < q) (hq' : q ≤ 1) (f : Row B V) (C : Graph V) (k : ℕ) :
    (longTests f C k).card*q^(2*k) ≤ cost f C q := by
  apply subset_cost hq (filter_subset ..)
  intro S hS
  obtain ⟨h,h'⟩ := (mem_filter.mp hS).2
  rw [unitVal,max_eq_left h.le]
  exact pow_le_pow_of_le_one hq.le hq' h'

theorem row_floor [Nonempty B] (hf : Blocks f) (hH : rich H k l univ)
    (hne : ∀ S ∈ C, S.Nonempty) (hc : ∀ G ∈ H, ∃ S ∈ C, S ⊆ lift f G)
    (hq : 0 < q) (hq' : q ≤ 1) (hl : q^2 ≤ l*q^(2*k)) :
    (Fintype.card B:ℝ)*q^2 ≤ 2 * cost f C q := by
  obtain ⟨T,ht,hs⟩ := retained hf hne
  by_cases ht' : Fintype.card B ≤ 2*T.card
  · have hu : (l:ℝ)*Fintype.card B ≤ (longTests f C k).card := by
      exact_mod_cast many_long hf hH hc ht' hs
    have hh := (mul_le_mul_of_nonneg_right hu (show 0 ≤ q^(2*k) by positivity)).trans
      (by_long hq hq' f C k)
    have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card B))
    linarith [show 0 ≤ (Fintype.card B:ℝ)*q^2 by positivity]
  · have hu : (Fintype.card B:ℝ) ≤ 2*(smallTests f C).card := by
      exact_mod_cast (show Fintype.card B ≤ 2*(smallTests f C).card by omega)
    exact (mul_le_mul_of_nonneg_right hu (sq_nonneg q)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by_small hq f C) (by norm_num))

end
end Flagship.Containers.Routing.Cross.Dense.Cells

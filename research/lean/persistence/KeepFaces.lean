import KeepSend

/-!
# An adjacent-layer inequality for weighted hereditary families
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

variable {L : Finset V → Prop}

def closedUnder (L : Finset V → Prop) :=
  ∀ ⦃R S⦄, L R → S ⊆ R → L S

def faces (L : Finset V → Prop) (W : Finset V) (j : ℕ) :=
  (W.powersetCard j).filter L

def faceMass (L : Finset V → Prop) (q : V → ℝ) (W : Finset V) (j : ℕ) :=
  ∑ R ∈ faces L W j, product q R

omit [DecidableEq V] in
theorem mass_nn (hq : ∀ v, 0 ≤ q v) (L : Finset V → Prop) (W : Finset V) (j : ℕ) :
    0 ≤ faceMass L q W j :=
  sum_nonneg fun S _ => Rounding.product_nn hq S

theorem adjacent_layers (hl : closedUnder L) (hq : ∀ v, 0 ≤ q v)
    (hn : W.card ≤ n) (ht : charge q W ≤ t) (hj : j ≤ n) :
    n * ((j:ℝ)+1) * faceMass L q W (j+1) ≤ ((n:ℝ)-j) * t * faceMass L q W j := by
  have hnj : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj)
  have h (R : Finset V) (hr : R ∈ faces L W (j+1)) := mem_powersetCard.mp (mem_filter.mp hr).1
  unfold faceMass
  rw [mul_sum,mul_sum]
  refine le_trans (sum_le_sum fun R hr => enters hq (h R hr).2 n)
    (le_trans (send (B:=faces L W j) (W:=W) (g:=flow q (n-j:ℝ)) (fun R hr => (h R hr).1) ?_ ?_)
      (sum_le_sum fun S hs => ?_))
  · intro R hr v hv
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans (h R hr).1,?_⟩,
      hl (mem_filter.mp hr).2 (erase_subset ..)⟩
    rw [card_erase_of_mem hv,(h R hr).2,Nat.add_sub_cancel]
  · intro P _ v _
    exact mul_nonneg (Rounding.product_nn hq P) (add_nonneg (mul_nonneg hnj (hq v))
      (sum_nonneg fun i _ => hq i))
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hs).1
  exact spends hq hs hc hn hj ht

end
end Flagship.Containers.Routing.Persistence

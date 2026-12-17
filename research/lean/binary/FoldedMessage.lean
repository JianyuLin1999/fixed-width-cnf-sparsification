import Mathlib

/-!
# Coefficient vectors, degree bounds and disjoint folded evaluations
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


abbrev Vec (p d : ℕ) := Fin d → ZMod p

theorem vec_card (p d : ℕ) [NeZero p] : Fintype.card (Vec p d) = p^d := by
  unfold Vec
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

def form {R : Type*} [Semiring R] (x : Fin d → R) : R[X] :=
    ∑ j, C (x j) * X ^ j.val

theorem form_coeff {R : Type*} [Semiring R] (x : Fin d → R) (j : Fin d) :
    (form x).coeff j.val = x j := by
  rw [form,finsetSum_coeff,sum_eq_single_of_mem j (mem_univ _)]
  · simp
  intro i _ hi
  rw [coeff_C_mul_X_pow,if_neg (fun he => hi (Fin.ext he.symm))]

theorem form_injective {R : Type*} [Semiring R] :
    Injective (form (d:=d) (R:=R)) := by
  intro x y he
  funext i
  rw [←form_coeff x i,←form_coeff y i,he]

theorem form_degree {R : Type*} [Semiring R] (x : Fin d → R) :
    (form x).natDegree ≤ d-1 := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)

variable [Fact p.Prime]

theorem generator (p : ℕ) [Fact p.Prime] :
    ∃ γ : ZMod p, IsPrimitiveRoot γ (p-1) := by
  obtain ⟨γ,h⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at h
  exact ⟨γ,IsPrimitiveRoot.coe_units_iff.mpr (h ▸ IsPrimitiveRoot.orderOf γ)⟩

def seed (γ : ZMod p) (K : ℕ) (i : Fin L) := γ^(K*i.val)

def slot (γ : ZMod p) (i : Fin L) (j : Fin K) := γ^j.val * seed γ K i

theorem slot_inj {γ : ZMod p} (hg : IsPrimitiveRoot γ (p-1)) (hl : K*L ≤ p-1) :
    Injective (fun v : Fin L × Fin K => slot γ v.1 v.2) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have hh (i : Fin L) (j : Fin K) : j.val+K*i.val < p-1 :=
    (show j.val+K*i.val < K*(i.val+1) by rw [Nat.mul_add,Nat.mul_one];omega).trans_le
    ((Nat.mul_le_mul_left K i.isLt).trans hl)
  simp only [slot,seed,←pow_add] at he
  have he' := hg.pow_inj (hh i j) (hh i' j') he
  have hi : i.val = i'.val := by
    rcases lt_trichotomy i.val i'.val with h|h|h
    · have h₁ := Nat.mul_le_mul_left K h
      rw [Nat.mul_succ] at h₁
      omega
    · exact h
    have h₁ := Nat.mul_le_mul_left K h
    rw [Nat.mul_succ] at h₁
    omega
  exact Prod.ext (Fin.ext hi) (show j = j' from Fin.ext (by rw [hi] at he'; exact Nat.add_right_cancel he'))

end
end Flagship.Folded

import JumbledCount

/-!
# The weighted count is a sum over actual ordered tuples
-/
namespace Robust.Mixing
open Finset
open scoped Classical
noncomputable section
variable {A : Type} {C : A → A → Prop} {n : ℕ} {c : ℝ}

def Legal (C : A → A → Prop) (z : Fin n → A) := ∀ i j, i ≠ j → C (z i) (z j)

theorem legal_cons (hs : ∀ {x y}, C x y → C y x) (x : A) (z : Fin n → A) :
    Legal C (Fin.cons x z) ↔ (∀ i, C x (z i)) ∧ Legal C z := by
  constructor
  · intro h
    constructor
    · intro i
      simpa using h 0 i.succ (Fin.succ_ne_zero i).symm
    intro i j hij
    simpa using h i.succ j.succ (by simpa)
  rintro ⟨h,hz⟩ i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · rename_i j; simpa using h j
  · rename_i i; simpa using hs (h i)
  · rename_i i j; simpa using hz i j (by simpa using hij)

def factor (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => c^i * factor c i

theorem factor_pos (hc : 0 < c) (n : ℕ) : 0 < factor c n := by
  induction n with
  | zero => simp [factor]
  | succ n ih => rw [factor]; positivity

theorem sum_rep [Fintype A] (hs : ∀ {x y}, C x y → C y x) (c : ℝ) (n : ℕ) (f : A → ℝ) :
    count C c n f = factor c n * ∑ z : Fin n → A,
      if Legal C z then (∏ i, f (z i)) else 0 := by
  induction n generalizing f with
  | zero => simp [count,factor,Legal]
  | succ n ih =>
    rw [count,factor,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)),
      Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [ih,← mul_assoc (c^n),mul_left_comm (f x),mul_sum (univ : Finset (Fin n → A))]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    change _ = if Legal C (Fin.cons x z) then ∏ i, f ((Fin.cons x z : Fin (n+1) → A) i) else 0
    rw [legal_cons hs,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,restricted,prod_ite_zero,mem_univ,true_implies]
    split_ifs <;> simp_all

def on (S : Finset A) (f : A → ℝ) (x : A) := if x ∈ S then f x else 0

theorem UnitWeight.on {f : A → ℝ} (hf : UnitWeight f) (S : Finset A) : UnitWeight (on S f) := by
  intro x
  unfold Mixing.on
  split
  · exact hf x
  norm_num

variable [Fintype A]

def tuples (C : A → A → Prop) (n : ℕ) (S : Finset A) :=
  univ.filter fun z : Fin n → A => Legal C z ∧ ∀ i, z i ∈ S

theorem total_on (S : Finset A) (f : A → ℝ) : total (on S f) = ∑ x ∈ S, f x := by
  simp [total,on]

theorem tuple_sum (hs : ∀ {x y}, C x y → C y x) (c : ℝ) (n : ℕ) (S : Finset A) (f : A → ℝ) :
    count C c n (on S f) =
      factor c n * ∑ z ∈ tuples C n S, ∏ i, f (z i) := by
  rw [sum_rep hs,tuples,sum_filter]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  simp only [on,prod_ite_zero,mem_univ,true_implies]
  split_ifs <;> tauto

end
end Robust.Mixing

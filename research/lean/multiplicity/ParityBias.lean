import ParityLeaf

/-!
# Signed mass in a family of Boolean assignments
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

def value (a : Bool) : ℝ := if a then 1 else -1

def charge (A : Assignment n) := ∏ i, value (A i)

def subtotal (S : Finset (Assignment n)) := ∑ A ∈ S, charge A

def sectionAt (S : Finset (Assignment n)) (i : Fin n) (a : Bool) :=
  S.filter fun A => A i = a

@[simp] theorem mem_section : A ∈ sectionAt S i a ↔ A ∈ S ∧ A i = a := mem_filter

theorem split (S : Finset (Assignment n)) (i : Fin n) (a : Bool) :
    subtotal S = subtotal (sectionAt S i a) + subtotal (sectionAt S i (!a)) ∧
    S.card = (sectionAt S i a).card + (sectionAt S i (!a)).card := by
  have he : sectionAt S i (!a) = S.filter fun A => ¬ A i = a := by
    ext A
    simp only [mem_section,mem_filter]
    cases A i <;> cases a <;> simp
  rw [he]
  exact ⟨(sum_filter_add_sum_filter_not S _ charge).symm,
    (card_filter_add_card_filter_not _).symm⟩

theorem trivial_bound (S : Finset (Assignment n)) : |subtotal S| ≤ S.card := by
  refine (abs_sum_le_sum_abs charge S).trans ?_
  have h (A : Assignment n) : |charge A| = 1 := by
    rw [charge,Finset.abs_prod]
    exact prod_eq_one (fun i _ => by unfold value; split <;> simp)
  simp [h]

def change (A : Assignment n) (i : Fin n) := update A i (!A i)

theorem negate (A : Assignment n) (i : Fin n) : charge (change A i) = -charge A := by
  unfold charge
  rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (fun j => value (A j)) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, value (change A i j) =
      ∏ j ∈ univ.erase i, value (A j) :=
    prod_congr rfl fun j hj => by rw [change,update_of_ne (mem_erase.mp hj).1]
  rw [he]
  have h : value (change A i i) = -value (A i) := by
    simp only [change,update_self]
    cases A i <;> simp [value]
  rw [h,mul_neg]

theorem balanced (hc : ∀ A ∈ S, change A i ∈ S) : subtotal S = 0 := by
  refine sum_involution (fun A _ => change A i) (fun A _ => by simp [negate]) ?_
    (fun A hA => hc A hA) ?_
  · intro A _ _ h
    have := congrFun h i
    simp [change] at this
  intro A _
  simp [change]

end
end Flagship.Binary.Parity

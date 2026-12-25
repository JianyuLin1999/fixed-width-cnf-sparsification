import NineCheck

/-!
# Encoding a finite profile as a natural number
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
def combine (x y : ℕ) := x ||| y

local instance : Std.Commutative combine := ⟨Nat.or_comm⟩
local instance : Std.Associative combine := ⟨Nat.or_assoc⟩

def code (P : Set9) := P.fold combine 0 (fun i => 2^i.val)

theorem code_bit (P : Set9) (i : ℕ) :
    (code P).testBit i = true ↔ ∃ j ∈ P, j.val = i := by
  induction P using Finset.induction_on with
  | empty => simp [code]
  | @insert j P hj ih =>
    rw [code,fold_insert hj,combine,Nat.testBit_or,Nat.testBit_two_pow]
    unfold code at ih
    simp [ih]

theorem code_small (P : Set9) : code P < 512 := by
  change code P < 2^9
  induction P using Finset.induction_on with
  | empty => simp [code]
  | @insert j P hj ih =>
    rw [code,fold_insert hj,combine]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) j.isLt) ih

theorem code_at (P : Set9) (i : Fin 9) :
    (code P).testBit i.val = true ↔ i ∈ P := by
  rw [code_bit]
  exact ⟨fun ⟨_,hj,he⟩ => Fin.ext he ▸ hj,fun h => ⟨_,h,rfl⟩⟩

theorem code_inj : Injective code := by
  intro P Q h
  ext i
  rw [←code_at,←code_at,h]

theorem code_inter (P Q : Set9) : code (P ∩ Q) = code P &&& code Q := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · let j : Fin 9 := ⟨i,hi⟩
    rw [Nat.testBit_and,Bool.eq_iff_iff,Bool.and_eq_true]
    change (code (P ∩ Q)).testBit j.val = true ↔
      (code P).testBit j.val = true ∧ (code Q).testBit j.val = true
    rw [code_at,code_at,code_at,mem_inter]
  have hx (S : Set9) : (code S).testBit i = false :=
    Nat.testBit_lt_two_pow ((code_small S).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)))
  rw [Nat.testBit_and,hx,hx,hx]
  rfl

theorem code_disjoint (P Q : Set9) : code P &&& code Q = 0 ↔ Disjoint P Q := by
  rw [←code_inter,←disjoint_iff_inter_eq_empty.symm,←code_inj.eq_iff]
  simp [code]

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

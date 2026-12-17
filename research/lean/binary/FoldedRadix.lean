import FoldedMessage

/-!
# Distinct exponents after Frobenius substitution
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


abbrev Digits (K u : ℕ) := Fin K → Fin u

def exponent (p : ℕ) (e : Digits K u) : ℕ :=
    ∑ j, p^j.val * (e j).val

theorem exponent_cons (p : ℕ) (e : Digits (K+1) u) :
    exponent p e = (e 0).val + p * exponent p (fun i => e i.succ) := by
  unfold exponent
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,mul_sum]
  simp only [Fin.val_succ,pow_succ',mul_assoc]

theorem exponent_lt (hu : u ≤ p) (e : Digits K u) : exponent p e < p^K := by
  induction K with
  | zero => simp [exponent]
  | succ K ih =>
    rw [exponent_cons,pow_succ']
    have he := ih (fun i => e i.succ)
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left p he)
    rw [Nat.mul_succ]
    omega

theorem exponent_injective (hp : 0 < p) (hu : u ≤ p) :
    Injective (exponent p (K:=K) (u:=u)) := by
  induction K with
  | zero => exact fun x y _ => Subsingleton.elim x y
  | succ K ih =>
    intro e f he
    rw [exponent_cons,exponent_cons] at he
    have h₁ := congrArg (fun a => a % p) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((e 0).isLt.trans_le hu),
      Nat.mod_eq_of_lt ((f 0).isLt.trans_le hu)] at h₁
    rw [h₁] at he
    have h₂ := ih (Nat.mul_left_cancel hp (Nat.add_left_cancel he))
    funext j
    exact Fin.cases (Fin.ext h₁) (fun i => congrFun h₂ i) j

theorem rewrite_product {R : Type*} [CommMonoid R] (x : R) (e : Digits K u) :
    ∏ i, (x ^ p^(i:Fin K).val) ^ (e i).val = x ^ exponent p e := by
  simp only [←pow_mul,prod_pow_eq_pow_sum,exponent]

end
end Flagship.Folded

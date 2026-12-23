import WalkCombination

/-!
# A finite bound for chosen numbers of labels and surviving clones
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Gates
variable {j : ℕ}

theorem quotient (hr : (k+1)*(k+1) ≤ r) :
    k < r/(k+1) ∧ r ≤ (k+2)*(r/(k+1)) := by
  have hn : k+1 ≤ r/(k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr hr
  refine ⟨hn,?_⟩
  have h' := Nat.div_add_mod r (k+1)
  have h'' : r % (k+1) < k+1 := Nat.mod_lt r (by omega)
  rw [Nat.succ_mul (k+1)]
  omega

def load (m r k : ℕ) := k/((k:ℝ)+2)*(r*zero m)
def tax (a : ℝ) := 1-log (1-exp (-a))

theorem affordable (hr : (k+1)*(k+1) ≤ r) :
    load m r k ≤ k*(((r/(k+1) : ℕ):ℝ)*zero m) := by
  have h : (r:ℝ) ≤ (k+2:ℝ)*((r/(k+1):ℕ):ℝ) := by exact_mod_cast (quotient hr).2
  unfold load
  rw [←mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,←mul_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg k)) (zero_pos _).le).trans_eq (by ring)

theorem tax_rule (ha : 0 < a) : exp (1-tax a) = 1-exp (-a) := by
  have he := exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  rw [tax,sub_sub_cancel,exp_log (sub_pos.mpr he)]

theorem finite (hm : 0 < m) (hk : 0 < k) (hk' : k ≤ m) (hr : (k+1)*(k+1) ≤ r)
    (hj : 2*j ≤ m) (hx : (2:ℝ)*j ≤ x) (ht : exp t * x = m)
    (hd : exp (1-d) ≤ 1-exp (-load m r k))
    (hh : (k+1:ℝ)*d + 2*log m ≤ j*t) :
    threshold m r ≤ (j:ℝ)/(k+1) + m*exp (-(m:ℝ)) := by
  have h := many hm hk' hk (affordable hr) hd (atom hj hx ht) hh
  exact (bound hm hk (quotient hr).1 (Nat.mul_div_le r _) j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h))
      (Nat.cast_nonneg _)))

end Gates

end
end Flagship.Containers.Routing.Half.Walk

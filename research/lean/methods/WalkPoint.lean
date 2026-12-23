import WalkBound

/-!
# Elementary lower estimates for a successful center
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

def divisor (j : ℕ) := (2:ℝ)^j * j.factorial

theorem divisor_pos (j : ℕ) : 0 < divisor j := by unfold divisor;positivity

theorem choose_lower (hm : 2*j ≤ m) :
    (m:ℝ)^j ≤ divisor j * m.choose j := by
  have h := Nat.pow_sub_le_descFactorial m j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hh : m^j ≤ 2^j*(j.factorial*m.choose j) :=
    (Nat.pow_le_pow_left (show m ≤ 2*(m+1-j) by omega) j).trans
      (by rw [mul_pow];exact Nat.mul_le_mul_left _ h)
  unfold divisor
  rw [mul_assoc]
  exact_mod_cast hh

theorem exact_j (m j : ℕ) :
    (m.choose j:ℝ)*zero m ≤ rare m j := by
  rw [rare,trial,half_sum,card_univ,Fintype.card_fin,zero,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let A := (univ : Finset (Fin m)).powersetCard j
  have h : (m.choose j:ℝ) = ∑ _S ∈ A, (1:ℝ) := by simp [A,card_powersetCard]
  rw [h]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=A) (f:=fun S => small j S.card)
    (fun S hs => mem_powerset.mpr (mem_powersetCard.mp hs).1) ?_)
  · exact sum_le_sum fun S hs => by simp [small,(mem_powersetCard.mp hs).2]
  intro S _ _
  unfold small
  split <;> norm_num

end Gates

end
end Flagship.Containers.Routing.Half.Walk

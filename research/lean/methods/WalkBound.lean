import WalkCost

/-!
# A finite obstruction to a uniform price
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

theorem nonnegative (hm : 0 < m) (n : ℕ) : 0 ≤ 1-survival m n := by
  exact sub_nonneg.mpr (pow_le_one₀ (by linarith [zero_le hm])
    (sub_le_self _ (zero_pos m).le))

theorem collapse_range (hm : 0 < m) (n k : ℕ) :
    0 ≤ collapse m n k ∧ collapse m n k ≤ 1 :=
  ⟨prod_nonneg (fun _ _ => nonnegative hm _),
    prod_le_one (fun _ _ => nonnegative hm _) (fun _ _ => sub_le_self _ (survive_pos hm _).le)⟩

theorem success_range (hm : 0 < m) (n k j : ℕ) :
    0 ≤ success m n k j ∧ success m n k j ≤ 1 := by
  have hl := collapse_range hm n k
  exact ⟨mul_nonneg (rare_bounds _ _).1 hl.1,mul_le_one₀ (rare_bounds _ _).2 hl.1 hl.2⟩

theorem barrier (hm : 0 < m) (hk : 0 < k) (hn : k < n) (hr : (k+1)*n ≤ r) (j : ℕ) :
    threshold m r ≤ (j:ℝ)/(k+1) + m * (1 - success m n k j)^n := by
  have hh : 0 ≤ 1-success m n k j := sub_nonneg.mpr (success_range hm n k j).2
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  intro x hx
  rcases hx with hx|⟨hx,h⟩
  · rw [hx];positivity
  have hl := (h (Site n k) (family n k) (rank hn hr) 1 le_rfl).trans
    (expected hm hn j (by positivity))
  rw [exact_price hk hn,one_div,inv_mul_eq_div,le_div_iff₀ hx] at hl
  rw [←sub_le_iff_le_add,le_div_iff₀ (by positivity : (0:ℝ) < k+1)]
  linarith only [hl]

theorem bound (hm : 0 < m) (hk : 0 < k) (hn : k < n) (hr : (k+1)*n ≤ r) (j : ℕ) :
    threshold m r ≤ (j:ℝ)/(k+1) + m * exp (-(n*success m n k j)) := by
  refine (barrier hm hk hn hr j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [←mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (success_range hm n k j).2)
    (by linarith [Real.add_one_le_exp (-success m n k j)]) _

end Gates

end
end Flagship.Containers.Routing.Half.Walk

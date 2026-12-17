import TreeFailure

/-!
# Every smaller leading multiplier fails on arbitrarily large ranks
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem tree_sharp (hβ : β < 4/3) (l : ℕ) :
    ∃ (r m : ℕ) (H : Graph (Fin r × Fin m)) (q δ p : ℝ),
      l ≤ r ∧ 2 ≤ r ∧ 0 < q ∧ q < δ ∧ δ < 1/2 ∧ 0 < p ∧ p < 1 ∧
      β * Real.log r * q ≤ p ∧ ranked H univ r ∧ TreeModel H univ r ∧
      Heavy q (4*δ*q*(r*m)) H ∧
      Real.exp (-(δ*p*(r*m))) < coin univ p (okay H) := by
  obtain ⟨r,x,t,hr,hr',hβ',hx,ht,hh⟩ := large_rate hβ l
  obtain ⟨m,hm,hp⟩ := sample_large_row hr' hx ht
  have hm' : 0 < m := by omega
  have hr₀ : 0 < r := by omega
  have hL : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  have ht' := (mul_pos hx hL).trans ht
  have h₁ : (2:ℝ) ≤ r := by exact_mod_cast hr'
  have h₂ : 4*(r:ℝ) < m := by exact_mod_cast hm
  have hw : (univ : Finset (Fin r)).Nonempty :=
    card_pos.mp (by simpa using hr₀)
  let H := blow ({univ} : Graph (Fin r)) m
  have h₃ : β * Real.log r < m * chance (t/m) :=
    (mul_lt_mul_of_pos_right hβ' hL).trans hp
  refine ⟨r,m,H,1/m,1/(4*(r:ℝ)),chance (t/m),hr,hr',by positivity,
    one_div_lt_one_div_of_lt (by positivity) h₂,?_,chance_pos (by positivity),chance_top _,?_,
    ?_,?_,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm (chance _)]
    exact h₃.le
  · simpa [H] using transversal_rank _ hw m
  · simpa [H] using transversal_tree hm' hw
  · rw [show 4*(1/(4*(r:ℝ)))*(1/m)*(r*m) = 1 by field_simp]
    exact transversal_heavy hm' _
  have he : coin univ (chance (t/m)) (okay H) = Real.exp (-(rateCurve r t)) := by
    simpa [H] using transversal_probability hm' hw ht'.le
  rw [he,Real.exp_lt_exp,neg_lt_neg_iff]
  refine hh.trans ?_
  field_simp
  linarith



end
end Flagship.Containers.Routing

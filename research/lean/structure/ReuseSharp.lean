import ReuseScaleSharp

/-!
# Failure below four thirds at each exact occurrence count
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem sharp {β : ℝ} (hd : 0 < d) (hβ : β < 4/3) (l : ℕ) :
    ∃ (k m : ℕ) (q δ p : ℝ),
      l ≤ k ∧ 2 ≤ k ∧ 0 < m ∧ 0 < q ∧ q < δ ∧ δ < 1/2 ∧ 0 < p ∧ p < 1 ∧
      β * Real.log (2*k:ℝ) * q ≤ p ∧
      (∀ E ∈ test d k m, E.card = 2*k) ∧
      Model (test d k m) univ (d+1) (2*k) ∧
      (∀ n r, Model (test d k m) univ n r → d < n) ∧
      Heavy q (4*δ*q*Fintype.card (Ground d k m)) (test d k m) ∧
      Real.exp (-(δ*p*Fintype.card (Ground d k m))) < coin univ p (okay (test d k m)) := by
  obtain ⟨k,m,t,hk,hk',hm,ht,hb,h⟩ := adjusted hβ l
  have hk₀ : 0 < k := by omega
  have hm₀ : 0 < m := by omega
  have h₁ : (2:ℝ) ≤ k := by exact_mod_cast hk'
  have h₂ : 8*(k:ℝ) < m := by exact_mod_cast hm
  have hr := power hd hk₀ hm₀
  refine ⟨k,m,1/m,1/(8*k),chance (t/m),hk,hk',hm₀,by positivity,
    one_div_lt_one_div_of_lt (by positivity) h₂,?_,chance_pos (by positivity),
    chance_top _,?_,hr.1,hr.2.1,hr.2.2,?_,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm (chance _)]
    exact hb.le
  · rw [extent]
    push_cast
    rw [show 4*(1/(8*(k:ℝ)))*(1/m)*(2*Fintype.card (Word d)*k*m) =
      Fintype.card (Word d) by field_simp; ring]
    exact (price_exact hd hk₀ hm₀).1
  apply lt_of_lt_of_le _ (bounds hd hk₀ hm₀ ht.le).1
  rw [Real.exp_lt_exp,neg_lt_neg_iff,extent]
  push_cast
  have hg : (0:ℝ) < Fintype.card (Word d) := Nat.cast_pos.mpr Fintype.card_pos
  rw [show 1/(8*(k:ℝ))*chance (t/m)*(2*Fintype.card (Word d)*k*m) =
    Fintype.card (Word d)*(m*chance (t/m)/4) by field_simp; ring]
  exact mul_lt_mul_of_pos_left h hg

end
end Flagship.Containers.Routing.Reused.Hierarchy

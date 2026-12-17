import LiftBarrier

/-!
# Sparse independent clique packings by a single avoidance estimate
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def crowd (n k d : ℕ) (p : ℝ) := p^(d.choose 2)*((n-k*d).choose d:ℝ)

theorem reserve_bound (hd : 0 < d) (hk : k*d ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hb : overlapsBounded n d p x) (hy : (2:ℝ)^d*x ≤ 1/2) :
    packError n d k p ≤ (n:ℝ)^(k*d) * Real.exp (-(crowd n k d p)/2) := by
  have h₀ := coin_mono hp hp' (W:=pairs n) (fun G _ => reserve_failure hd hk G)
  rw [coin_sum _ _ _ (fun S => shield complete (powersetCard d (univ \ S)))] at h₀
  refine h₀.trans ((sum_le_sum (g:=fun _ => Real.exp (-(crowd n k d p)/2)) ?_).trans ?_)
  swap
  · rw [sum_const,nsmul_eq_mul,layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (k*d))
      (Real.exp_pos _).le
  intro S hs
  have h : powersetCard d (univ \ S) ⊆ layer n d :=
    fun U hu => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hu).2⟩
  refine (none_bounds hp hp' hx hb h).2.trans ?_
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    (mem_powersetCard.mp hs).2,Real.exp_le_exp,crowd]
  linarith [mul_le_mul_of_nonneg_right hy
    (by positivity : 0 ≤ p^d.choose 2 * ((n-k*d).choose d:ℝ))]

theorem reserve_quarter (hd : 0 < d) (hk : k*d ≤ n) (hn : 0 < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ x) (hb : overlapsBounded n d p x) (hy : (2:ℝ)^d*x ≤ 1/2)
    (hu : 2*((k:ℝ)*d*Real.log n+3) ≤ crowd n k d p) :
    packError n d k p ≤ 1/4 := by
  refine (reserve_bound hd hk hp hp' hx hb hy).trans ?_
  have h : (n:ℝ)^(k*d) = Real.exp ((k:ℝ)*d*Real.log n) := by
    rw [←Nat.cast_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [h,←Real.exp_add]
  refine le_trans (b:=Real.exp (-3)) (Real.exp_le_exp.mpr (by linarith)) ?_
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 3])

def wedge (d : ℕ) := (2:ℝ)^d * fudge d

theorem wedge_pos (d : ℕ) : 0 < wedge d := by unfold wedge fudge; positivity

theorem binomial_room (hk : 2*(k*d) ≤ n) (hn : 4*d ≤ n) :
    (n:ℝ)^d ≤ wedge d * (n-k*d).choose d := by
  have hb := binomial_lower (show 2*d+1 ≤ n-k*d+1 by omega)
  rw [Nat.add_sub_cancel] at hb
  refine (pow_le_pow_left₀ (by positivity)
    (show (n:ℝ) ≤ 2*↑(n-k*d+1:ℕ) by exact_mod_cast (by omega : n ≤ 2*(n-k*d+1))) d).trans ?_
  rw [mul_pow,wedge,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)


end
end Flagship.Containers.Routing.Universality.Pivot

import PivotIsolate

/-!
# A second-moment inequality with a common lower estimate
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


def averageMissed (n Δ : ℕ) (p : ℝ) := coin (pairs n) p (missed Δ)

theorem average_eq (n Δ : ℕ) (p : ℝ) :
    averageMissed n Δ p = ∑ v : Fin n, coin (pairs n) p (outside Δ v) :=
  coin_sum univ _ _ (outside Δ)

theorem average_low (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (hb : overlapsBounded n (Δ+1) p x) (hr : p^((Δ+1).choose 2) ≤ 1/2) :
    n * low n Δ p ≤ averageMissed n Δ p := by
  rw [average_eq]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun v _ => isolate_low hp hp' hx hb hr v)

theorem missed_square (n Δ : ℕ) (p : ℝ) :
    coin (pairs n) p (fun G => missed Δ G ^ 2) =
      ∑ v : Fin n, ∑ w : Fin n, coin (pairs n) p
        (fun G => outside Δ v G * outside Δ w G) := by
  unfold missed
  simp only [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [coin_sum _ _ _ (fun v G => ∑ w : Fin n, outside Δ v G * outside Δ w G)]
  exact sum_congr rfl fun v _ => coin_sum _ _ _ (fun w G => outside Δ v G * outside Δ w G)

theorem second_bound (hΔ : 2 ≤ Δ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (hb : overlapsBounded n (Δ+1) p x) (hy : (2:ℝ)^(Δ+1)*x ≤ 1)
    (hr : p^((Δ+1).choose 2) ≤ 1/2) :
    coin (pairs n) p (fun G => missed Δ G ^ 2) ≤ averageMissed n Δ p +
      Real.exp (dependence n Δ (2^(Δ+1)*x) p) * averageMissed n Δ p ^ 2 := by
  let c := Real.exp (dependence n Δ (2^(Δ+1)*x) p)
  have hc : 0 < c := Real.exp_pos _
  have h (v w : Fin n) : coin (pairs n) p (fun G => outside Δ v G * outside Δ w G) ≤
      (if w = v then coin (pairs n) p (outside Δ v) else 0) + c*low n Δ p ^ 2 := by
    by_cases he : w = v
    · subst w
      simp only [outside_sq,if_true]
      exact le_add_of_nonneg_right (by positivity)
    rw [if_neg he,zero_add]
    exact isolate_pair hΔ hp hp' hx hb hy (Ne.symm he)
  rw [missed_square]
  refine (sum_le_sum (fun v _ => sum_le_sum fun w _ => h v w)).trans ?_
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,←average_eq]
  have hl : 0 < low n Δ p := Real.exp_pos _
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (average_low hp hp' hx hb hr) 2) hc.le
  change _ ≤ _ + c * _
  linarith

end
end Flagship.Containers.Routing.Universality.Pivot

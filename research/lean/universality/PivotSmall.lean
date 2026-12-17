import PivotUniform

/-!
# Embedding all small remainders with tileable complements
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


theorem speed_ratio (h : 0 < n) (α η : ℝ) :
    rate n (α+2*η) = rate n (α+η) / (factor (η/6) n)^6 := by
  unfold rate factor
  rw [←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    ←Real.rpow_sub (by positivity : (0:ℝ) < n)]
  congr 1
  push_cast
  ring

theorem small_loss (hp : Parameters n d Δ D b ρ α η)
    (hx : 0 < m) (hm : m + t*d = n) (hm' : 2*m ≤ n)
    (ha : abundant G d (n%d)) (hs : fits d b m s) (hu : abundant G d s)
    (hd : ((Δ+1:ℕ):ℝ) ≤ factor (η/6) n)
    (hj : 32*Universality.scale n ≤ factor (η/6) n ^ 2)
    (hr : rate n (α+η) ≤ 1) :
    coin (pairs n) (rate n (α+η)) (lossAt G d Δ ρ m) ≤ room (Universality.scale n) := by
  have hn : 0 < n := by omega
  have hj' : 4 ≤ Universality.scale n := by unfold Universality.scale;omega
  have h : 0 < factor (η/6) n := by unfold factor;positivity
  have hs' := scale_q h hj (rate_pos hn (α+η)).le
  rw [←speed_ratio hn] at hs'
  refine (simultaneous hj' (scale_pairs n) (rate_pos hn (α+2*η)) hs' hr
    (fun _ => integral_price hp hx hm hm' ha hs hu)).trans ?_
  rw [speed_ratio hn]
  have hk := (pair_count m).trans ((Nat.pow_le_pow_left
    (by omega : m ≤ n) 2).trans (scale_square n))
  exact uniform_bound hx hj' (rate_pos hn _) hk hd hj _

end
end Flagship.Containers.Routing.Universality.Pivot

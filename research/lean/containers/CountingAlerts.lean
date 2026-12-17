import RowChoices

/-!
# The cost of an arbitrary assignment averaged over all row choices
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

def exchange (v : V) : Equiv.Perm ((V → Fin m) × Fin m) where
  toFun z := (update z.1 v z.2,z.1 v)
  invFun z := (update z.1 v z.2,z.1 v)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

variable [Fintype V]

theorem switch_sum (v : V) (f : (V → Fin m) → ℝ) :
    (m:ℝ) * (∑ t, f t) = ∑ t, ∑ i, f (update t v i) := by
  have h := Equiv.sum_comp (exchange v (m:=m)) (fun z : (V → Fin m) × Fin m => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [exchange, Equiv.coe_fn_mk] at h
  simpa [mul_sum] using h.symm

theorem alerts_project (W : Finset V) (H : Graph V) (K : V × Fin m → Graph (V × Fin m))
    (X : Finset V) :
    (m:ℝ) * (∑ t, alerts W (chooseRow H K t) X) ≤
      ∑ t : V → Fin m, alerts (W ×ˢ univ) K (copy X t) := by
  unfold alerts
  simp_rw [sum_product]
  rw [sum_comm,mul_sum,sum_comm (s:=univ) (t:=W)]
  refine sum_le_sum fun v _ => ?_
  rw [switch_sum v (fun t => fired (chooseRow H K t v) (insert v X))]
  exact sum_le_sum fun t _ => sum_le_sum fun i _ => replace_choice H K t v i X

theorem pressure_project [NeZero m] (ha : 0 ≤ a) (W : Finset V) (H : Graph V)
    (K : V × Fin m → Graph (V × Fin m)) :
    (∑ t, (m:ℝ) * pressure W (m*a) (chooseRow H K t)) ≤
      ∑ _t : V → Fin m, pressure (W ×ˢ univ) a K := by
  refine le_trans ?_ (one_per_row ha (alerts_mono (W ×ˢ univ) K) W)
  unfold pressure
  simp_rw [←law_scale]
  rw [←law_sum,←law_sum]
  refine law_mono (by positivity) fun X _ => ?_
  simpa only [mul_sum] using alerts_project W H K X



end
end Flagship.Containers.Routing

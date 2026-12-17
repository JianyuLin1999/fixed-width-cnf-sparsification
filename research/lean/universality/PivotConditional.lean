import PivotShield

/-!
# Sequential bounds for avoiding a list of witnesses
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}


omit [DecidableEq ι] in
theorem force_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (he : E ⊆ W)
    (ha : ∀ i ∈ L, A i ⊆ W) :
    p^E.card * (1-boost A L E p) * coin W p (shield A L) ≤
      coin W p (fun X => mark (E ⊆ X) * shield A L X) := by
  have h := coin_mono hp hp' (W:=W) (fun X _ => force_loss A L E X)
  let f := fun i X => mark (A i \ E ⊆ X) * shield A L X
  rw [coin_plus,coin_sum (neighbors A L E) W p f] at h
  have hs : (∑ i ∈ neighbors A L E, coin W p (f i)) ≤
      boost A L E p * coin W p (shield A L) := by
    rw [boost,sum_mul]
    refine sum_le_sum fun i hi => pin_anti hp hp'
      (sdiff_subset.trans (ha _ (mem_filter.mp hi).1)) (shield_anti ..)
  rw [coin_force he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem witness_step (hp : 0 ≤ p) (hp' : p ≤ 1) (he : A o ⊆ W)
    (ha : ∀ i ∈ L, A i ⊆ W) :
    (1-p^(A o).card) * coin W p (shield A L) ≤ coin W p (shield A (insert o L)) ∧
      coin W p (shield A (insert o L)) ≤
       (1-p^(A o).card*(1-boost A L (A o) p)) * coin W p (shield A L) := by
  have h : coin W p (shield A L) = coin W p (shield A (insert o L)) +
      coin W p (fun X => mark (A o ⊆ X) * shield A L X) := by
    rw [←coin_plus]
    exact congrArg _ (funext (shield_drop A L o))
  have hx := pin_anti hp hp' he (shield_anti A L)
  have hy := force_bound hp hp' he ha
  constructor <;> linarith

end
end Flagship.Containers.Routing.Universality.Pivot

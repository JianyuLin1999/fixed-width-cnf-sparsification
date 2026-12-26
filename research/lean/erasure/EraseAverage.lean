import ForceLaw

/-!
# Averages over product subsets
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def cell (W : Finset V) (p : ℝ) (X : Finset V) :=
  p^X.card * (1-p)^(W.card-X.card)

def avg (W : Finset V) (p : ℝ) (f : Finset V → ℝ) :=
  ∑ X ∈ W.powerset, cell W p X * f X

theorem cell_pos (hp : 0 < p) (hp' : p < 1) (W X : Finset V) :
    0 < cell W p X := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)

theorem avg_congr (hc : ∀ X ⊆ W, f X = g X) (p : ℝ) : avg W p f = avg W p g :=
  sum_congr rfl (fun X hx => by rw [hc X (mem_powerset.mp hx)])

theorem avg_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ W, f X ≤ g X) :
    avg W p f ≤ avg W p g := by
  apply sum_le_sum
  intro X hx
  exact mul_le_mul_of_nonneg_left (hfg X (mem_powerset.mp hx))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem avg_scale (W : Finset V) (p x : ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => x * f X) = x * avg W p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_plus (W : Finset V) (p : ℝ) (f g : Finset V → ℝ) :
    avg W p (fun X => f X + g X) = avg W p f + avg W p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_lin (W : Finset V) (p a b : ℝ) (f g : Finset V → ℝ) :
    avg W p (fun X => a * f X + b * g X) = a * avg W p f + b * avg W p g := by
  rw [avg_plus,avg_scale,avg_scale]

@[simp] theorem avg_empty (p : ℝ) (f : Finset V → ℝ) : avg ∅ p f = f ∅ := by
  simp [avg,cell]

theorem avg_insert [DecidableEq V] (hi : i ∉ W) (p : ℝ) (f : Finset V → ℝ) :
    avg (insert i W) p f = (1-p) * avg W p f + p * avg W p (fun X => f (insert i X)) := by
  unfold avg cell
  rw [sum_powerset_insert hi,card_insert_of_notMem hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun X hx => ?_
    have hc := card_le_card (mem_powerset.mp hx)
    rw [show W.card+1-X.card = W.card-X.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl fun X hx => ?_
  have hn : i ∉ X := fun h => hi (mem_powerset.mp hx h)
  rw [card_insert_of_notMem hn,Nat.add_sub_add_right,pow_succ]
  ring

@[simp] theorem avg_const (W : Finset V) (p x : ℝ) : avg W p (fun _ => x) = x := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert v W hv ih => rw [avg_insert hv,ih]; ring

theorem avg_pos (hp : 0 < p) (hp' : p < 1) (hf : ∀ X ⊆ W, 0 < f X) :
    0 < avg W p f :=
  sum_pos (fun X hx => mul_pos (cell_pos hp hp' W X) (hf X (mem_powerset.mp hx)))
    ⟨∅,mem_powerset.mpr (empty_subset W)⟩

end
end Flagship.Containers.Routing.Erasure

import LogRankQuestion

/-!
# Independent Bernoulli trials with vertex-dependent probabilities
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
def Strict (p q : V → ℝ) : Prop := ∀ i, p i < q i
scoped infix:50 " ≺ " => Strict

theorem Strict.le (h : p ≺ a) : p ≤ a := fun i => (h i).le
theorem Strict.trans (h : p ≺ a) (g : a ≺ b) : p ≺ b := fun i => (h i).trans (g i)
theorem Strict.trans_le (h : p ≺ a) (g : a ≤ b) : p ≺ b := fun i => (h i).trans_le (g i)

def ray (x : ℝ) : V → ℝ := fun _ => x

@[simp] theorem ray_apply (x : ℝ) (i : V) : ray x i = x := rfl

theorem strict_ray (hx : 0 < x) : (0 : V → ℝ) ≺ ray x := fun _ => hx
theorem ray_lt (hx : x < 1) : (ray x : V → ℝ) ≺ 1 := fun _ => hx
theorem times_pos (ha : 0 ≺ a) (hb : 0 ≺ b) : 0 ≺ a*b := fun i => mul_pos (ha i) (hb i)

def cell (W : Finset V) (p : V → ℝ) (X : Finset V) :=
  ∏ v ∈ W, if v ∈ X then p v else 1-p v

def avg (W : Finset V) (p : V → ℝ) (f : Finset V → ℝ) :=
  ∑ X ∈ W.powerset, cell W p X * f X

theorem cell_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (W X : Finset V) :
    0 ≤ cell W p X := by
  apply prod_nonneg
  intro i _
  split
  · exact hp i
  exact sub_nonneg.mpr (hp' i)

theorem cell_pos (hp : 0 ≺ p) (hp' : p ≺ 1) (W X : Finset V) :
    0 < cell W p X := by
  apply prod_pos
  intro i _
  split
  · exact hp i
  exact sub_pos.mpr (hp' i)

theorem avg_congr (hc : ∀ X ⊆ W, f X = g X) (p : V → ℝ) : avg W p f = avg W p g :=
  sum_congr rfl (fun X hx => by rw [hc X (mem_powerset.mp hx)])

theorem avg_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ W, f X ≤ g X) :
    avg W p f ≤ avg W p g := by
  apply sum_le_sum
  intro X hx
  exact mul_le_mul_of_nonneg_left (hfg X (mem_powerset.mp hx))
    (cell_nn hp hp' W X)

theorem avg_scale (W : Finset V) (p : V → ℝ) (x : ℝ) (f : Finset V → ℝ) :
    avg W p (fun X => x * f X) = x * avg W p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_plus (W : Finset V) (p : V → ℝ) (f g : Finset V → ℝ) :
    avg W p (fun X => f X + g X) = avg W p f + avg W p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_lin (W : Finset V) (p : V → ℝ) (a b : ℝ) (f g : Finset V → ℝ) :
    avg W p (fun X => a * f X + b * g X) = a * avg W p f + b * avg W p g := by
  rw [avg_plus,avg_scale,avg_scale]

@[simp] theorem avg_empty (p : V → ℝ) (f : Finset V → ℝ) : avg ∅ p f = f ∅ := by
  simp [avg,cell]

theorem avg_insert [DecidableEq V] (hi : i ∉ W) (p : V → ℝ) (f : Finset V → ℝ) :
    avg (insert i W) p f =
      (1-p i) * avg W p f + p i * avg W p (fun X => f (insert i X)) := by
  unfold avg cell
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun X hx => ?_
    rw [prod_insert hi,if_neg (show i ∉ X from fun h => hi (mem_powerset.mp hx h)),mul_assoc]
  refine sum_congr rfl fun X _ => ?_
  rw [prod_insert hi,if_pos (mem_insert_self _ _),mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  simp [show j ≠ i from fun h => hi (h ▸ hj)]

@[simp] theorem avg_const (W : Finset V) (p : V → ℝ) (x : ℝ) : avg W p (fun _ => x) = x := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert v W hv ih => rw [avg_insert hv,ih]; ring

theorem avg_pos (hp : 0 ≺ p) (hp' : p ≺ 1) (hf : ∀ X ⊆ W, 0 < f X) :
    0 < avg W p f :=
  sum_pos (fun X hx => mul_pos (cell_pos hp hp' W X) (hf X (mem_powerset.mp hx)))
    ⟨∅,mem_powerset.mpr (empty_subset W)⟩

theorem avg_ray (W : Finset V) (x : ℝ) (f : Finset V → ℝ) :
    avg W (ray x) f = Erasure.avg W x f := by
  classical
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i W hi ih => rw [avg_insert hi,Erasure.avg_insert hi,ih,ih,ray_apply]

end
end Flagship.Containers.Routing.Vertex

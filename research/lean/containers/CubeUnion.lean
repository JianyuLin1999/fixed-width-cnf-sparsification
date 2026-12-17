import CloneCube

/-!
# A product sample in several independent rounds
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

def op (W : Finset V) (t : ℝ) (f : Finset V → ℝ) :=
  ∑ X ∈ W.powerset, t^X.card * f X

theorem op_insert (hv : v ∉ W) (t : ℝ) (f : Finset V → ℝ) :
    op (insert v W) t f = op W t f + t * op W t (fun X => f (insert v X)) := by
  unfold op
  rw [sum_powerset_insert hv,mul_sum]
  congr 1
  refine sum_congr rfl fun X hx => ?_
  rw [card_insert_of_notMem (fun h => hv (mem_powerset.mp hx h)),pow_succ]
  ring

omit [DecidableEq V] in
theorem op_plus (W : Finset V) (t u : ℝ) (f g : Finset V → ℝ) :
    op W t (fun X => f X + u * g X) = op W t f + u * op W t g := by
  unfold op
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem op_union (W : Finset V) (t u : ℝ) (f : Finset V → ℝ) :
    op W t (fun X => op W u (fun Y => f (X ∪ Y))) = op W (t+u+t*u) f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [op]
  | @insert v W hv ih =>
    simp only [op_insert hv,union_insert,insert_union,insert_idem]
    rw [op_plus _ _ _ (fun X => op W u (fun Y => f (X ∪ Y)))
          (fun X => op W u (fun Y => f (insert v (X ∪ Y)))),
        op_plus _ _ _ (fun X => op W u (fun Y => f (insert v (X ∪ Y))))
          (fun X => op W u (fun Y => f (insert v (X ∪ Y)))),
        ih, ih (fun Z => f (insert v Z))]
    ring

def odds (a : ℝ) := Real.exp a - 1

theorem odds_nonneg (ha : 0 ≤ a) : 0 ≤ odds a :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha)

@[simp] theorem odds_one (a : ℝ) : 1 + odds a = Real.exp a := by unfold odds; ring

def law (W : Finset V) (a : ℝ) (f : Finset V → ℝ) : ℝ :=
  op W (odds a) f / (Real.exp a)^W.card

omit [DecidableEq V] in
theorem law_plus (W : Finset V) (a u : ℝ) (f g : Finset V → ℝ) :
    law W a (fun X => f X + u * g X) = law W a f + u * law W a g := by
  unfold law
  rw [op_plus]
  ring

omit [DecidableEq V] in
@[simp] theorem law_const (W : Finset V) (a u : ℝ) :
    law W a (fun _ => u) = u := by
  unfold law op
  rw [←sum_mul,cube_eval,odds_one]
  field_simp

omit [DecidableEq V] in
theorem law_mono (ha : 0 ≤ a) {f g : Finset V → ℝ} (hf : ∀ X ⊆ W, f X ≤ g X) :
    law W a f ≤ law W a g := by
  unfold law
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun X hx => mul_le_mul_of_nonneg_left (hf X (mem_powerset.mp hx))
      (pow_nonneg (odds_nonneg ha) _))) (by positivity)

theorem law_union (W : Finset V) (a b : ℝ) (f : Finset V → ℝ) :
    law W a (fun X => law W b (fun Y => f (X ∪ Y))) = law W (a+b) f := by
  have h : odds a + odds b + odds a * odds b = odds (a+b) := by
    unfold odds
    rw [Real.exp_add]
    ring
  unfold law
  have hh : ∀ (g : Finset V → ℝ) (c : ℝ),
      op W (odds a) (fun X => g X/c) = op W (odds a) g / c := by
    intro g c
    simp only [op, mul_div_assoc, sum_div]
  rw [hh, op_union,h,Real.exp_add,mul_pow]
  ring

end
end Flagship.Containers.Routing

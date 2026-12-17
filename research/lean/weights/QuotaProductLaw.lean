import PivotalTrade

/-!
# Independent arrivals with a separate rate for each vertex
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

def line (w : V → ℝ) (t : ℝ) (X : Finset V) :=
  ∏ v ∈ X, odds (t*w v)

def mean (W : Finset V) (w : V → ℝ) (t : ℝ) (f : Finset V → ℝ) :=
  Real.exp (-(t * ∑ v ∈ W, w v)) * ∑ X ∈ W.powerset, line w t X * f X

omit [DecidableEq V] in
theorem line_nn (ht : 0 ≤ t) (hw : ∀ v ∈ W, 0 ≤ w v) (hx : X ⊆ W) :
    0 ≤ line w t X := prod_nonneg fun v hv => odds_nonneg (mul_nonneg ht (hw v (hx hv)))

omit [DecidableEq V] in
theorem monotone (ht : 0 ≤ t) (hw : ∀ v ∈ W, 0 ≤ w v)
    (hf : ∀ X ⊆ W, f X ≤ g X) : mean W w t f ≤ mean W w t g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun X hx =>
    mul_le_mul_of_nonneg_left (hf X (mem_powerset.mp hx)) (line_nn ht hw (mem_powerset.mp hx))))
    (Real.exp_pos _).le

omit [DecidableEq V] in
theorem same (h : ∀ X ⊆ W, f X = g X) (w : V → ℝ) (t : ℝ) :
    mean W w t f = mean W w t g := by
  rw [mean,mean]
  congr 1
  exact sum_congr rfl fun _ hx => by rw [h _ (mem_powerset.mp hx)]

omit [DecidableEq V] in
theorem linear (W : Finset V) (w : V → ℝ) (t x y : ℝ) (f g : Finset V → ℝ) :
    mean W w t (fun X => x*f X+y*g X) = x*mean W w t f + y*mean W w t g := by
  simp only [mean,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
theorem times (W : Finset V) (w : V → ℝ) (t x : ℝ) (f : Finset V → ℝ) :
    mean W w t (fun X => x*f X) = x*mean W w t f := by
  simpa using linear W w t x 0 f f

theorem insert_mean (hv : v ∉ W) (w : V → ℝ) (t : ℝ) (f : Finset V → ℝ) :
    mean (insert v W) w t f = Real.exp (-(t*w v))*mean W w t f +
      (1-Real.exp (-(t*w v)))*mean W w t (fun X => f (insert v X)) := by
  have he : (∑ X ∈ W.powerset, line w t (insert v X) * f (insert v X)) =
      odds (t*w v) * ∑ X ∈ W.powerset, line w t X * f (insert v X) := by
    rw [mul_sum]
    exact sum_congr rfl fun X hx => by
      rw [line,line,prod_insert (fun h => hv (mem_powerset.mp hx h)),mul_assoc]
  simp only [mean,sum_powerset_insert hv,sum_insert hv,he,mul_add,neg_add,Real.exp_add]
  rw [odds,Real.exp_neg (t*w v)]
  field_simp

end
end Flagship.Containers.Routing.Profile

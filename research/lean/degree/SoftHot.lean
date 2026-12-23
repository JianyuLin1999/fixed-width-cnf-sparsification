import SoftSlope

/-!
# Paying for vertices with a large cost of insertion
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def hot (f : Finset V → ℝ) (W X : Finset V) :=
  W.filter fun v => Real.log 3 ≤ f (insert v X) - f X

theorem bill_hot (hf : Monotone f) (W X : Finset V) :
    (hot f W X).card * wt f X ≤ 3/2 * flux f W X := by
  have ht (v : V) :
      bit (Real.log 3 ≤ f (insert v X) - f X) * wt f X ≤
        3/2 * (wt f X - wt f (insert v X)) := by
    by_cases h : Real.log 3 ≤ f (insert v X) - f X
    · have h₁ : 3 * wt f (insert v X) ≤ wt f X := by
        rw [wt,wt,←Real.exp_log (by norm_num : (0:ℝ) < 3),←Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [bit,if_pos h]
      linarith
    · have h₁ := Real.exp_le_exp.mpr (neg_le_neg (hf (subset_insert v X)))
      rw [bit,if_neg h,wt,wt]
      linarith
  rw [hot,←sum_boole,sum_mul,flux,mul_sum]
  exact sum_le_sum fun v _ => ht v

theorem hot_mean (hf : Monotone f) (W : Finset V) (ha : 0 < a) :
    law W a (fun X => (hot f W X).card * wt f X) ≤
      3/2 * speed W f a * law W a (wt f) := by
  refine (law_mono ha.le (fun X _ => bill_hot hf W X)).trans_eq ?_
  rw [law_scale,speed,mul_assoc,div_mul_cancel₀ _ (positive W ha.le f).ne']

theorem choose_rate (hf : ∀ X, 0 ≤ f X) (W : Finset V) (ht : 0 < t) :
    ∃ a, t/4 < a ∧ a < t ∧ 3/2 * speed W f a ≤ 2/t * cost W f t := by
  have h₀ : 0 < t/4 := by positivity
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope (cost W f) (speed W f) (show t/4 < t by linarith)
    (fun x hx => (rate W (h₀.trans_le hx.1) f).continuousAt.continuousWithinAt)
    (fun x hx => rate W (h₀.trans hx.1) f)
  refine ⟨a,ha.1,ha.2,?_⟩
  have h₁ := (eq_div_iff (by linarith : t-t/4 ≠ 0)).mp he
  rw [show 2/t * cost W f t = 2 * cost W f t / t by ring,le_div_iff₀ ht]
  linarith only [h₁,nonnegative hf W h₀.le]

end
end Flagship.Containers.Routing.Soft

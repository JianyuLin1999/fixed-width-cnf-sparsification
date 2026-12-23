import WalkMoment

/-!
# One-sided risk estimates from the product bounds
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}
variable {O : Finset Ω} {μ : Ω → ℝ} {g : Ω → V → ℝ}

open Real

def light (O : Finset Ω) (u : V → ℝ) (g : Ω → V → ℝ)
    (H : Graph V) (x : ℝ) :=
  O.filter fun ω => value (g ω) H ≤ value u H - x

theorem tail (hr : ranked H W r) (ha : 0 ≤ a) (hu : ∀ i, 1 ≤ u i)
    (hb : 0 ≤ β) (hs : (r:ℝ)*β*(1+β)^r ≤ 1)
    (hm : ∀ ω ∈ O, 0 ≤ μ ω) (hg : ∀ ω ∈ O, ∀ i, 0 ≤ g ω i)
    (hJ : Joint O μ a β 1 u g W) (x : ℝ) :
    (∑ ω ∈ light O u g H x, μ ω) ≤ exp (-(a*x)) := by
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans (b := ∑ ω ∈ O, μ ω * debt H a u (g ω)) ?_
    (moment hr ha hu hb hs hm hg zero_le_one hJ)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := light O u g H x)
    (t := O) (f := fun ω => μ ω * debt H a u (g ω)) (filter_subset _ _)
    (fun ω hω _ => mul_nonneg (hm ω hω) (exp_pos _).le))
  refine sum_le_sum fun ω hω => ?_
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hω
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith only [h₂]) ha)) (hm ω h₁)

theorem half_rule (hb : 0 ≤ β) (hs : (r:ℝ)*β ≤ 1/2) :
    (r:ℝ)*β*(1+β)^r ≤ 1 := by
  have he : exp (1/2) ≤ 2 := by
    have h : exp (1/2)^2 = exp 1 := by rw [sq,←exp_add]; norm_num
    nlinarith [exp_one_lt_three]
  have hd : (1+β)^r ≤ 2 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+β ≤ exp β by linarith [add_one_le_exp β]) r).trans ?_
    rw [←exp_nat_mul]
    exact (exp_le_exp.mpr hs).trans he
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hb]

end
end Flagship.Containers.Routing.Half.Walk

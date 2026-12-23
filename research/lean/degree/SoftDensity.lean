import SoftPin

/-!
# A finite tilt and its energy bound
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

/-- Weight relative to the independent product sample. -/
def wt (f : Finset V → ℝ) (X : Finset V) := Real.exp (-f X)

def cost (W : Finset V) (f : Finset V → ℝ) (a : ℝ) :=
  -Real.log (law W a (wt f))

omit [DecidableEq V] in
theorem positive (W : Finset V) (ha : 0 ≤ a) (f : Finset V → ℝ) :
    0 < law W a (wt f) := by
  refine div_pos ?_ (by positivity)
  refine sum_pos' (fun X _ => mul_nonneg (pow_nonneg (odds_nonneg ha) _) (Real.exp_pos _).le)
    ⟨∅,by simp,?_⟩
  simp [wt,Real.exp_pos]

omit [DecidableEq V] in
theorem nonnegative (hf : ∀ X, 0 ≤ f X) (W : Finset V) (ha : 0 ≤ a) :
    0 ≤ cost W f a := by
  have h : law W a (wt f) ≤ law W a (fun _ => 1) :=
    law_mono ha fun X _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf X))
  rw [law_const] at h
  exact neg_nonneg.mpr (Real.log_nonpos (positive W ha f).le h)

omit [DecidableEq V] in
theorem below (hb : Based H W) (ha : 0 ≤ a) (hf : ∀ X, Legal H X → f X = 0) :
    cost W f a ≤ loss (odds a) H W := by
  have hh : law W a (okay H) ≤ law W a (wt f) := by
    refine law_mono ha fun X _ => ?_
    by_cases hl : Legal H X
    · simp [wt,okay,hl,hf X hl]
    · exact (show okay H X = 0 by simp [okay,hl]).trans_le (Real.exp_pos _).le
  obtain ⟨h,h'⟩ := log_okay (fun E he => (hb E he).1) ha W
  exact (neg_le_neg (Real.log_le_log h hh)).trans_eq (by rw [h',neg_neg])

omit [DecidableEq V] in
theorem budget (W : Finset V) (ha : 0 ≤ a) (f : Finset V → ℝ) :
    law W a (fun X => f X * wt f X) ≤ cost W f a * law W a (wt f) := by
  have hh : law W a (fun X => f X * wt f X - cost W f a * wt f X) ≤
      law W a (fun X => law W a (wt f) - wt f X) := by
    refine law_mono ha fun X _ => ?_
    have he : Real.exp (f X - cost W f a) * wt f X = law W a (wt f) := by
      rw [wt,←Real.exp_add,show f X - cost W f a + -f X = -cost W f a by ring,
          cost,neg_neg,Real.exp_log (positive W ha f)]
    linarith only [he,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f X - cost W f a))
      (show 0 ≤ wt f X from (Real.exp_pos _).le)]
  rw [split_mean,split_mean,law_const,law_scale] at hh
  linarith

end
end Flagship.Containers.Routing.Soft

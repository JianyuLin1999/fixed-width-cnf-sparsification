import ConfidenceAverage
import ConfidenceCondition

/-!
# The two available continuation bounds
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def Valid (W : Finset V) (w : V → ℝ) (k : ℕ) (M C t : ℝ) :=
  ∀ H : Graph V, ranked H W k → ∀ T : ℝ, 0 ≤ T → T ≤ M → Costly H w T →
    survive H W w t ≤ Real.exp (C - t*T)

theorem clipped {A₀ : ℝ} (h : u ≤ Real.exp A₀) (h' : u ≤ Real.exp (A₀+y+z)) (hz : 0 ≤ z) :
    u ≤ Real.exp A₀ * (Real.exp y + z) := by
  have h₁ := mul_le_mul_of_nonneg_left h' (Real.exp_pos (-z)).le
  rw [←Real.exp_add,show -z+(A₀+y+z)=A₀+y by ring,Real.exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)))
  nlinarith [mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg z) (Real.exp_pos A₀).le]

theorem two_bounds (hr : ranked H W k) (hw : ∀ v, 0 < w v)
    (ht : 0 ≤ t) (h₀ : 0 ≤ T) (hu : T ≤ M) (hc : Costly H w T)
    (large : Valid W w k M C t) (small : Valid W w d M B₀ t) (X : Finset V) :
    mean W w t (fun Y => okay H (X ∪ Y)) ≤
      Real.exp (C-t*T) * (Real.exp (B₀-C) + t * (okay H X * bill H X d w)) := by
  by_cases hx : Legal H X
  · have hh : 0 ≤ bill H X d w := nn hw _
    have hl : max 0 (T - bill H X d w) ≤ M :=
      max_le (h₀.trans hu) (by linarith)
    rw [show okay H X = 1 from if_pos hx,one_mul]
    apply clipped
    · exact (project hw ht (fun _ _ h => live_legal h)).trans
        (large _ (live_rank hr X) _ h₀ hu (live_price hc hx))
    · apply le_trans (project hw ht (fun _ _ h => short_legal h d))
      refine (small _ (short_rank hr X d) _ (le_max_left _ _) hl (short_price hw hc hx d)).trans
        (Real.exp_le_exp.mpr ?_)
      linarith [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (T-bill H X d w)) ht]
    exact mul_nonneg ht hh
  simp only [absent hx,show okay H X = 0 from if_neg hx,zero_mul,mul_zero,add_zero]
  positivity

end
end Flagship.Containers.Routing.Precision

import EdgeSlope
import DyadMean

/-!
# Differentiating a weighted sum on the Boolean lattice
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def advance (W : Finset V) (w : V → ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  ∑ j ∈ W, w j * f (insert j X)

def pool (W : Finset V) (w : V → ℝ) (s : ℝ) (f : Finset V → ℝ) :=
  ∑ X ∈ W.powerset, Profile.line w s X * f X

omit [DecidableEq V] in
theorem scale_pool (W : Finset V) (w : V → ℝ) (s : ℝ) (f : Finset V → ℝ) :
    exp (s * ∑ v ∈ W, w v) * mean W w s f = pool W w s f := by
  rw [mean,←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
  rfl

theorem pool_d (W : Finset V) (w : V → ℝ) (s : ℝ) (f : Finset V → ℝ) :
    HasDerivAt (fun r => pool W w r f) (pool W w s (advance W w f)) s := by
  have he : advance W w f = fun X => (∑ v ∈ W, w v) * f X + gen W w f X := by
    funext X
    rw [advance,gen,Finset.sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [←scale_pool]
  have hd := (((hasDerivAt_id' s).mul_const (∑ v ∈ W, w v)).exp).fun_mul
    (Profile.rate W w s f)
  exact hd.congr_deriv (by rw [he,mean_add,Profile.times]; ring)

omit [DecidableEq V] in
theorem change_pool {F : ℝ → Finset V → ℝ} (W : Finset V) (w : V → ℝ)
    (h : ∀ X, HasDerivAt (fun r => F r X) (g X) s) :
    HasDerivAt (fun r => pool W w r (fun X => F r X - F s X)) (pool W w s g) s := by
  apply HasDerivAt.fun_sum (A:=fun X r => Profile.line w r X * (F r X - F s X))
  intro X _
  have hd : DifferentiableAt ℝ (fun r => Profile.line w r X) s := by
    unfold Profile.line odds
    fun_prop
  exact (hd.hasDerivAt.fun_mul ((h X).sub_const (F s X))).congr_deriv (by simp)

theorem varying {F : ℝ → Finset V → ℝ} (W : Finset V) (w : V → ℝ)
    (h : ∀ X, HasDerivAt (fun r => F r X) (g X) s) :
    HasDerivAt (fun r => pool W w r (F r))
      (pool W w s (fun X => advance W w (F s) X + g X)) s := by
  have he (r : ℝ) : pool W w r (F r) =
      pool W w r (F s) + pool W w r (fun X => F r X - F s X) := by
    unfold pool
    rw [←sum_add_distrib]
    exact sum_congr rfl fun X _ => by ring
  rw [show (fun r => pool W w r (F r)) =
    fun r => pool W w r (F s) + pool W w r (fun X => F r X - F s X) from funext he]
  apply ((pool_d W w s (F s)).fun_add (change_pool W w h)).congr_deriv
  simp only [pool,mul_add,sum_add_distrib]

omit [DecidableEq V] in
theorem pool_zero (W : Finset V) (w : V → ℝ) (f : Finset V → ℝ) :
    pool W w 0 f = f ∅ := by
  unfold pool
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [Profile.line]
  intro X _ hn
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hn
  rw [Profile.line,prod_eq_zero hv (by simp [odds]),zero_mul]

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

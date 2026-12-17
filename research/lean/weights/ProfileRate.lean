import ProfileBlocks

/-!
# The derivative is the sum of the one-bit increments
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

def gen (W : Finset V) (w : V → ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  ∑ v ∈ W, w v * (f (insert v X)-f X)

theorem rate_insert (hv : v ∉ W) (w : V → ℝ) (t : ℝ) (f : Finset V → ℝ) :
    mean (insert v W) w t (gen (insert v W) w f) =
    Real.exp (-(t*w v)) *
      (mean W w t (gen W w f)+w v*(mean W w t (fun X => f (insert v X))-mean W w t f)) +
    (1-Real.exp (-(t*w v))) * mean W w t (gen W w (fun X => f (insert v X))) := by
  have he : gen (insert v W) w f = fun X =>
      1*gen W w f X + w v * (1*f (insert v X) + (-1)*f X) := by
    ext X;rw [gen,gen,sum_insert hv];ring
  have hh : (fun X => gen (insert v W) w f (insert v X)) =
      gen W w (fun X => f (insert v X)) := by
    ext X
    simp only [gen,sum_insert hv,insert_idem,sub_self,mul_zero,zero_add]
    exact sum_congr rfl fun u _ => by rw [insert_comm u v]
  rw [insert_mean hv,hh,he,linear,linear];ring

theorem rate (W : Finset V) (w : V → ℝ) (t : ℝ) (f : Finset V → ℝ) :
    HasDerivAt (fun u => mean W w u f) (mean W w t (gen W w f)) t := by
  induction W using Finset.induction_on generalizing f with
  | empty =>
    simpa [mean,line,gen] using hasDerivAt_const t (f ∅)
  | @insert v W hv ih =>
    have h := (((hasDerivAt_id' t).mul_const (w v)).neg).exp
    simp only [insert_mean hv (f:=f)]
    rw [rate_insert hv]
    exact ((h.fun_mul (ih f)).fun_add
      ((h.const_sub 1).fun_mul (ih (fun X => f (insert v X))))).congr_deriv (by simp only [Pi.neg_apply];ring)

end
end Flagship.Containers.Routing.Profile

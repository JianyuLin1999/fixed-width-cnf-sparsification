import PeakMoment

/-!
# A lower-tail estimate under independent sampling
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
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem quadratic (ha : 0 ≤ a) :
    Real.exp (-a) ≤ 1-a+a^2/2 := by
  let f (u : ℝ) := 1-u+u^2/2-Real.exp (-u)
  let g (u : ℝ) := -1 + u + Real.exp (-u)
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    refine ((((hasDerivAt_id' u).const_sub 1).add
      (((hasDerivAt_id' u).pow 2).div_const 2)).sub
      (hasDerivAt_id' u).neg.exp).congr_deriv ?_
    unfold g
    norm_num
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici _)
    · exact fun u _ => (hd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hd u).hasDerivWithinAt
    intro u _
    unfold g
    linarith [Real.one_sub_le_exp_neg u]
  have hu := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
  simp [f] at hu
  linarith

def countRate (w : V → ℝ) (t : ℝ) (X : Finset V) := ∑ v ∈ X, hitRate (t*w v)

omit [DecidableEq V] in
theorem tilt (hw : ∀ v, 0 < w v) (ht : 0 < t) (ha : 0 ≤ a) (X : Finset V) :
    Profile.line w t X * Real.exp (-a * countRate w t X) ≤
      Profile.line w (Real.exp (-a)*t) X := by
  rw [countRate,mul_sum,Real.exp_sum,Profile.line,Profile.line,←prod_mul_distrib]
  refine prod_le_prod (fun v _ => mul_nonneg (Profile.factor_pos ht (hw v)).le
    (Real.exp_pos _).le) ?_
  intro v _
  rw [mul_assoc]
  exact odds_tilt (mul_pos ht (hw v)) ha

omit [DecidableEq V] in
theorem moment (hw : ∀ v, 0 < w v) (ht : 0 < t) (ha : 0 ≤ a) (S : Finset V)
    (s : ℝ) (hs : s = ∑ v ∈ S, w v) :
    mean S w t (fun X => Real.exp (-a * countRate w t X)) ≤
      Real.exp (-(t*s) + Real.exp (-a)*t*s) := by
  subst s
  rw [Real.exp_add,Profile.mean]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine le_trans (sum_le_sum (fun X _ => tilt hw ht ha X)) ?_
  have hh := Profile.fixed S w (Real.exp (-a)*t) 1
  simp only [mean,mul_one] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(Real.exp (-a)*t*∑ v ∈ S, w v)))
  rw [hh,←Real.exp_add,neg_add_cancel,Real.exp_zero]

end
end Flagship.Containers.Routing.Precision

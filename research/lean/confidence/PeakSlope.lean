import PeakLinks

/-!
# Discounted price and the exact singleton term of the derivative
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

theorem exposed_sites (hw : Legal H X) (W : Finset V) (w : V → ℝ) :
    gen W w (okay H) X = -(∑ v ∈ sites (live H X) W, w v) := by
  rw [gen,sites,sum_filter,←sum_neg_distrib]
  refine sum_congr rfl fun v _ => ?_
  have he : {v} ∈ live H X ↔ ¬ Legal H (insert v X) :=
    ⟨fun h => (open_one.mp ⟨hw,h⟩).2,fun h => (open_one.mpr ⟨hw,h⟩).2⟩
  by_cases h : Legal H (insert v X) <;> simp [he,okay,hw,h]

theorem best_local (hg : Best H W w α G) (X : Finset V) :
    adjusted W w α G * okay H X ≤
      1 * (okay H X * Fragments.price w (live H X)) + α * gen W w (okay H) X := by
  by_cases h : Legal H X
  · have hu := hg.2 _ (residual_cover h)
    rw [exposed_sites h]
    unfold adjusted at *
    simpa only [okay,if_pos h,mul_one,one_mul,mul_neg,sub_eq_add_neg] using hu
  have ht : gen W w (okay H) X = 0 := sum_eq_zero fun v _ => by
    have : ¬ Legal H (insert v X) := fun he => h (he.mono (subset_insert v X))
    simp [okay,h,this]
  simp [ht,okay,h]

theorem best_speed (hr : ranked H W i) (hw : ∀ v, 0 < w v) (hg : Best H W w α G)
    (ht : 0 < t) :
    adjusted W w α G ≤ (Real.exp (i/t)-α)*speed H W w t := by
  have hw₀ (v) (_ : v ∈ W) := hw v
  have hw₁ (v) (_ : v ∈ W) := (hw v).le
  have h₁ := Profile.monotone ht.le hw₁ (fun X _ => best_local hg X)
  rw [Profile.times,Profile.linear,Profile.weighted hr.base ht hw₀,one_mul] at h₁
  have h₂ := Profile.monotone ht.le hw₁ (fun Z hz => Profile.polynomial hr ht hw₀ hz)
  rw [Profile.times] at h₂
  have h₃ := Profile.velocity hr.base ht hw₀
  rw [speed,←mul_div_assoc,le_div_iff₀ (Profile.safe hr.base ht.le hw₀).1,sub_mul]
  rw [←h₃,mul_neg α,sub_neg_eq_add,survive]
  exact h₁.trans (add_le_add (by rwa [←h₃] at h₂) le_rfl)

end
end Flagship.Containers.Routing.Precision

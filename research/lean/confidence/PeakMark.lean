import PeakTilt

/-!
# Forcing a given vertex in a decreasing event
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

omit [DecidableEq V] in
theorem entry_mono (h : H ⊆ K) (X : Finset V) :
    okay K X ≤ okay H X := by
  by_cases hx : Legal K X
  · have he : Legal H X := fun E hE => hx E (h hE)
    simp [okay,hx,he]
  rw [okay,if_neg hx,okay]
  split <;> norm_num

omit [DecidableEq V] in
theorem loss_mono (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (h : H ⊆ K) (W : Finset V) :
    survive K W w t ≤ survive H W w t :=
  Profile.monotone ht (fun v _ => (hw v).le) (fun X _ => entry_mono h X)

theorem insert_point (hw : ∀ v, 0 < w v) (ht : 0 < t)
    (hv : v ∈ W) (H : Graph V) :
    mean W w t (fun X => if v ∈ X then okay H X else 0) ≤
      (1-Real.exp (-(t*w v)))*survive H W w t := by
  let f := fun X => if v ∈ X then okay H X else 0
  have he : mean (W.erase v) w t f = 0 := by
    rw [←Profile.fixed (W.erase v) w t 0]
    refine Profile.same ?_ _ _
    intro X hx
    exact if_neg fun h => notMem_erase _ _ (hx h)
  have hi : (fun X => f (insert v X)) = fun X => okay H (insert v X) := by
    ext X
    exact if_pos (mem_insert_self _ _)
  have hm : mean (W.erase v) w t (fun X => okay H (insert v X)) ≤
      survive (H) (W.erase v) w t := by
    refine Profile.monotone ht.le (fun u _ => (hw u).le) ?_
    intro X _
    by_cases h : Legal H (insert v X)
    · simp [okay,h,h.mono (subset_insert v X)]
    rw [okay,if_neg h,okay]
    split <;> norm_num
  change mean W w t f ≤ _
  rw [←insert_erase hv,Profile.insert_mean (notMem_erase _ _),he,hi,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ (miss_low (mul_pos ht (hw v))).le
  unfold survive at *
  rw [Profile.insert_mean (notMem_erase _ _)]
  linarith [mul_le_mul_of_nonneg_left hm (Real.exp_pos (-(t*w v))).le]

end
end Flagship.Containers.Routing.Precision

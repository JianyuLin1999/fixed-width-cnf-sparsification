import DyadQuantities

/-!
# Two bounds from the induction on the ground set
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

def Exposed (H : Graph V) (W : Finset V) (w : V → ℝ) (t b : ℝ) :=
  ∀ S ⊆ W, exp (-(t * ∑ v ∈ S, w v)) * survive (outside H S) (W \ S) w t ≤
    exp (-(b * ∑ v ∈ S, w v)) * survive H W w t

theorem restrict_mean (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : S ⊆ W)
    (h : ∀ X ⊆ W, Legal H (insert v X) → Disjoint S X) :
    allow H W w t v ≤ exp (-(t * ∑ i ∈ S, w i)) * survive (outside H S) (W \ S) w t := by
  have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
  let g (X : Finset V) := if Disjoint S X then (1:ℝ) else 0
  let A := survive (outside H S) (W \ S) w t
  have he : mean S w t (fun X => A * g X) = exp (-(t * ∑ i ∈ S, w i)) * A := by
    rw [Profile.times,mul_comm]
    exact congrArg (· * A) (Profile.missing Subset.rfl w t)
  apply le_trans _ he.le
  unfold allow
  rw [←union_sdiff_of_subset hs,Profile.blocks hd]
  refine Profile.monotone ht (fun i _ => (hw i).le) ?_
  intro X hx
  by_cases hx' : Disjoint S X
  · simp only [g,hx',if_true,mul_one,A,survive]
    refine Profile.monotone ht (fun i _ => (hw i).le) ?_
    intro Y _
    by_cases hY : Legal H (insert v (X ∪ Y))
    · have ha : Legal (outside H S) Y := fun E he hy =>
        hY E (mem_filter.mp he).1 (hy.trans (subset_union_right.trans (subset_insert _ _)))
      simp [okay,hY,ha]
    simp only [okay,if_neg hY];split <;> norm_num
  simp only [g,hx',if_false,mul_zero]
  apply le_of_eq
  rw [←Profile.fixed (W \ S) w t 0]
  refine mean_congr fun Y hy => ?_
  have hn : ¬Legal H (insert v (X ∪ Y)) := fun hh =>
    hx' ((h _ (union_subset (hx.trans hs) (hy.trans sdiff_subset)) hh).mono_right subset_union_left)
  simp [okay,hn]

theorem pin_ceil (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (h : Exposed H W w t b) (v : V) :
    allow H W w t v ≤ exp (-(b * deg H W w v)) * survive H W w t := by
  apply le_trans _ (h (adj H W v) (adj_sub H W v))
  refine restrict_mean hw ht (adj_sub H W v) ?_
  intro X _ hx
  refine disjoint_left.mpr ?_
  intro y hy hY
  exact hx _ (adj_mem.mp hy).2 (insert_subset (mem_insert_self _ _)
    (singleton_subset_iff.mpr (mem_insert_of_mem hY)))

theorem pin_identity (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hv : v ∈ W) :
    survive H W w t ≤
      exp (-(t*w v)) * survive (outside H {v}) (W \ {v}) w t +
      (1-exp (-(t*w v))) * allow H W w t v := by
  have he : insert v (W \ {v}) = W := by simp [hv]
  have hi : v ∉ W \ {v} := by simp
  have h₁ (f : Finset V → ℝ) := Profile.insert_mean hi w t f
  simp only [he] at h₁
  have h₂ : allow H W w t v = mean (W \ {v}) w t (fun X => okay H (insert v X)) := by
    rw [allow,h₁];simp only [insert_idem];ring
  rw [h₂,survive,h₁]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) le_rfl
  refine Profile.monotone ht (fun i _ => (hw i).le) ?_
  intro X _
  by_cases hh : Legal H X
  · have ho : Legal (outside H {v}) X := fun E he => hh E (mem_filter.mp he).1
    simp [okay,hh,ho]
  simp only [okay,if_neg hh];split <;> norm_num

end
end Flagship.Containers.Routing.Precision.Dyad

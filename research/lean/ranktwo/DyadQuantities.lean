import DyadMean

/-!
# Unnormalised means of the costs and the available-site probabilities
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

def allow (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) (v : V) :=
  mean W w t (fun X => okay H (insert v X))

def paid (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) (g : V → ℝ) :=
  ∑ v ∈ W, g v * (survive H W w t - allow H W w t v)

def freeSum (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :=
  ∑ v ∈ W, w v * deg H W w v * allow H W w t v

def whole (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :=
  mean W w t (fun X => okay H X * Fragments.price w (live H X))

theorem force_le (H : Graph V) (v : V) (X : Finset V) :
    okay H (insert v X) ≤ okay H X := by
  by_cases h : Legal H (insert v X)
  · have ht : Legal H X := fun E he hs => h E he (hs.trans (subset_insert _ _))
    simp [okay,h,ht]
  simp only [okay,if_neg h]
  split <;> simp

theorem allow_bounds (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (v : V) :
    0 ≤ allow H W w t v ∧ allow H W w t v ≤ survive H W w t := by
  refine ⟨?_,Profile.monotone ht (fun i _ => (hw i).le) fun _ _ => force_le H v _⟩
  rw [←Profile.fixed W w t 0]
  exact Profile.monotone ht (fun i _ => (hw i).le) fun _ _ => by unfold okay; split <;> simp

theorem expand_paid (H : Graph V) (W : Finset V) (X : Finset V) (g : V → ℝ) :
    okay H X * ∑ v ∈ blocked H W X, g v =
    ∑ v ∈ W, g v * (okay H X - okay H (insert v X)) := by
  rw [blocked,sum_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : Legal H (insert v X)
  · have ht : Legal H X := fun E he hs => h E he (hs.trans (subset_insert _ _))
    simp [okay,ht,h]
  simp [okay,h,mul_comm]

theorem paid_sum (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) (g : V → ℝ) :
    mean W w t (fun X => okay H X * ∑ v ∈ blocked H W X, g v) = paid H W w t g := by
  simp_rw [expand_paid]
  rw [mean_sum W (fun v X => g v * (okay H X - okay H (insert v X)))]
  refine sum_congr rfl fun v _ => ?_
  rw [Profile.times,mean_sub]
  rfl

theorem available_sum (H : Graph V) (W : Finset V) (w : V → ℝ) (t : ℝ) :
    mean W w t (fun X => okay H X * ∑ v ∈ W \ blocked H W X, w v * deg H W w v) =
      freeSum H W w t := by
  let g := fun v => w v * deg H W w v
  have he (X : Finset V) : okay H X * ∑ v ∈ W \ blocked H W X, g v =
      ∑ v ∈ W, g v * okay H (insert v X) := by
    have ht := sum_sdiff (f:=g) (block_sub H W X)
    rw [eq_sub_of_add_eq ht,mul_sub,expand_paid,Finset.mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change mean W w t (fun X => okay H X * ∑ v ∈ W \ blocked H W X, g v) = _
  simp_rw [he]
  rw [mean_sum W (fun v X => g v * okay H (insert v X))]
  exact sum_congr rfl fun v _ => Profile.times _ _ _ _ _

end
end Flagship.Containers.Routing.Precision.Dyad

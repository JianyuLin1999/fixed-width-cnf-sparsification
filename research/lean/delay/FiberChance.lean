import FiberPower
import FlexEntropy

/-!
# Inclusion probabilities and availability under conditioning
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def clock (p : ℝ) := -log (1-p)

theorem clock_pos (hp : 0 < p) (hu : p < 1) : 0 < clock p :=
  neg_pos.mpr (log_neg (by linarith) (by linarith))

theorem clock_exp (hu : p < 1) : exp (-clock p) = 1-p := by
  rw [clock,neg_neg,exp_log (by linarith)]

theorem clock_bound (hu : p < 1) : (1-p)*clock p ≤ p := by
  have hx := sub_pos.mpr hu
  have he := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at he
  have hb := mul_le_mul_of_nonneg_left he hx.le
  rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at hb
  unfold clock
  linarith only [hb]

theorem chance_nn (hp : 0 < p) (hu : p < 1) (W : Finset V) (H : Graph V) (Y : Finset V) :
    0 ≤ chance W p H Y := by
  apply Vertex.avg_nn (strict_ray hp).le (ray_lt hu).le
  intro _ _
  unfold okay
  split <;> norm_num

theorem chance_one (hp : 0 < p) (hu : p < 1) (W : Finset V) (H : Graph V) (Y : Finset V) :
    chance W p H Y ≤ 1 := by
  apply Vertex.avg_mono (strict_ray hp).le (ray_lt hu).le
  intro _ _
  unfold okay
  split <;> norm_num

theorem chance_pos (hp : 0 < p) (hu : p < 1) (W : Finset V) (hs : Legal H Y) :
    0 < chance W p H Y := by
  refine Vertex.avg_positive_at (strict_ray hp) (ray_lt hu) ?_ (empty_subset _) ?_
  · intro _ _
    unfold okay; split <;> norm_num
  simp [okay,hs]

theorem initial_pos (hp : 0 < p) (hu : p < 1) (hb : Based H W) :
    0 < chance W p H ∅ :=
  chance_pos hp hu W (fun E he h => (hb E he).1.ne_empty (subset_empty.mp h))

theorem chance_mono (hp : 0 < p) (hu : p < 1) (W : Finset V) (H : Graph V) (hs : X ⊆ Y) :
    chance W p H Y ≤ chance W p H X := by
  apply Vertex.avg_le (strict_ray hp).le (ray_lt hu).le
  intro _ _
  unfold okay
  split
  · next hl => rw [if_pos (hl.mono (union_subset_union_right hs))]
  split <;> norm_num

theorem chance_join (hs : A ⊆ W) (p : ℝ) (H : Graph V) (X : Finset V) :
    Vertex.avg (W \ A) (Vertex.ray p) (fun Y => chance A p H (Y ∪ X)) = chance W p H X := by
  unfold chance
  conv_rhs => arg 1; rw [←sdiff_union_of_subset hs]
  rw [join_avg disjoint_sdiff_self_left]
  apply Vertex.avg_congr
  intro Y _
  apply Vertex.avg_congr
  intro S _
  rw [←union_assoc,union_comm S]

def avail (W : Finset V) (p : ℝ) (H : Graph V) (i : V) :=
  chance W p H {i} / chance W p H ∅

def deficit (W : Finset V) (p : ℝ) (H : Graph V) (A : Finset V) :=
  ∑ i ∈ A, (1 - avail W p H i)

theorem avail_nn (hp : 0 < p) (hu : p < 1) (W : Finset V) (H : Graph V) (i : V) :
    0 ≤ avail W p H i := div_nonneg (chance_nn hp hu _ _ _) (chance_nn hp hu _ _ _)

theorem avail_le (hp : 0 < p) (hu : p < 1) (hb : Based H W) (i : V) :
    avail W p H i ≤ 1 :=
  (div_le_one (initial_pos hp hu hb)).mpr (chance_mono hp hu _ _ (empty_subset _))

theorem deficit_nn (hp : 0 < p) (hu : p < 1) (hb : Based H W) (A : Finset V) :
    0 ≤ deficit W p H A :=
  sum_nonneg fun i _ => sub_nonneg.mpr (avail_le hp hu hb i)

end
end Flagship.Containers.Routing.Fibers

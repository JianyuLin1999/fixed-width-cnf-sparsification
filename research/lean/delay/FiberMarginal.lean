import FiberEntropy

/-!
# Expected section cost and the sum of local deficits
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

theorem joined (hs : A ⊆ W) (p : ℝ) (H : Graph V) :
    Vertex.avg (W \ A) (Vertex.ray p) (chance A p H) = chance W p H ∅ := by
  simpa using chance_join hs p H ∅

theorem joined_insert (hs : A ⊆ W) (p : ℝ) (H : Graph V) (i : V) :
    Vertex.avg (W \ A) (Vertex.ray p) (fun Y => chance A p H (insert i Y)) = chance W p H {i} := by
  simpa using chance_join hs p H {i}

theorem average_cost (hs : A ⊆ W) (hp : 0 < p) (hu : p < 1) (hb : Based H W) :
    Vertex.avg (W \ A) (Vertex.ray p) (fun Y => chance A p H Y * (-log (chance A p H Y))) ≤
      chance W p H ∅ * (clock p * deficit W p H A) := by
  apply (Vertex.avg_le (W:=W \ A) (strict_ray hp).le (ray_lt hu).le
    (fun Y _ => log_section hp hu H A Y)).trans
  rw [Vertex.avg_scale,deficit,mul_left_comm _ (clock p)]
  refine le_of_eq (congrArg (clock p * ·) ?_)
  have he (g : Finset V → V → ℝ) :
      Vertex.avg (W \ A) (Vertex.ray p) (fun Y => ∑ i ∈ A, g Y i) =
        ∑ i ∈ A, Vertex.avg (W \ A) (Vertex.ray p) (fun Y => g Y i) := by
    simp only [Vertex.avg,mul_sum]
    rw [sum_comm]
  rw [he,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Vertex.avg_minus,joined hs,joined_insert hs,avail,mul_sub,mul_one,
    mul_comm (chance W p H ∅),div_mul_cancel₀ _ (initial_pos hp hu hb).ne']

theorem section_cost (hs : A ⊆ W) (hp : 0 < p) (hu : p < 1) (hb : Based H W) :
    -log (chance A p H ∅) ≤ clock p * deficit W p H A := by
  apply le_of_mul_le_mul_left _ (initial_pos hp hu hb)
  apply le_trans _ (average_cost hs hp hu hb)
  conv_lhs => rw [←joined hs,←Vertex.avg_mul]
  apply Vertex.avg_le (strict_ray hp).le (ray_lt hu).le
  intro Y _
  rcases (chance_nn hp hu A H Y).eq_or_lt with he|he
  · simp only [←he,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left
    (neg_le_neg (log_le_log he (chance_mono hp hu A H (empty_subset Y)))) he.le

end
end Flagship.Containers.Routing.Fibers

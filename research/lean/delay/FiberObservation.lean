import FiberChance
import FiberGate

/-!
# Observing a set of coordinates outside a block or inside it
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

def hit (W : Finset V) (p : ℝ) (H : Graph V) (B : Finset V) (K : Graph V) :=
  Vertex.avg W (Vertex.ray p) (fun X => okay H X * Erasure.mark K (X ∩ B))

def slice (B : Finset V) (p : ℝ) (H K : Graph V) (Y : Finset V) :=
  Vertex.avg B (Vertex.ray p) (fun X => okay H (X ∪ Y) * Erasure.mark K X)

theorem hit_far (hs : A ⊆ W) (hd : Disjoint B A) (p : ℝ) (H K : Graph V) :
    hit W p H B K =
      Vertex.avg (W \ A) (Vertex.ray p) (fun Y => chance A p H Y * Erasure.mark K (Y ∩ B)) := by
  unfold hit
  conv_lhs => arg 1; rw [←sdiff_union_of_subset hs]
  rw [join_avg disjoint_sdiff_self_left]
  apply Vertex.avg_congr
  intro Y _
  rw [chance,←Vertex.avg_mul]
  apply Vertex.avg_congr
  intro X hx
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hx),
    union_empty,union_comm Y]

theorem hit_near (hs : B ⊆ W) (p : ℝ) (H K : Graph V) :
    hit W p H B K = Vertex.avg (W \ B) (Vertex.ray p) (slice B p H K) := by
  unfold hit
  conv_lhs => arg 1; rw [←sdiff_union_of_subset hs]
  rw [join_avg disjoint_sdiff_self_left]
  apply Vertex.avg_congr
  intro Y hy
  apply Vertex.avg_congr
  intro X hx
  have hd : Disjoint Y B := disjoint_sdiff_self_left.mono_left hy
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,
    empty_union,inter_eq_left.mpr hx,union_comm Y]

theorem slice_bounds (hp : 0 < p) (hu : p < 1) (B : Finset V) (H K : Graph V)
    (Y : Finset V) :
    0 ≤ slice B p H K Y ∧ slice B p H K Y ≤ chance B p H Y ∧
      slice B p H K Y ≤ Vertex.mass B (Vertex.ray p) K := by
  have h₀ := (strict_ray (V:=V) hp).le
  have h₁ := (ray_lt (V:=V) hu).le
  refine ⟨?_, Vertex.avg_le h₀ h₁ ?_,Vertex.avg_le h₀ h₁ ?_⟩
  · apply Vertex.avg_nn h₀ h₁
    intro X _
    unfold okay Erasure.mark
    split_ifs <;> norm_num
  · intro X _
    unfold okay Erasure.mark
    split_ifs <;> norm_num
  intro X _
  unfold okay Erasure.mark
  split_ifs <;> norm_num

end
end Flagship.Containers.Routing.Fibers

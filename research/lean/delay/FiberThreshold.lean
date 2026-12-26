import FiberMarginal
import FiberObservation

/-!
# Cutting off sections with high conditional cost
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

def good (A B : Finset V) (p : ℝ) (H : Graph V) (M : ℝ) :=
  B.powerset.filter fun X => exp (-M) ≤ chance A p H X

theorem good_ideal (hp : 0 < p) (hu : p < 1) (hb : Based H W)
    (hs : A ⊆ W) (hm : clock p * deficit W p H A ≤ M) (B : Finset V) :
    IdealOn B (good A B p H M) := by
  refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩,
    fun _ h => mem_powerset.mp (mem_filter.mp h).1,?_⟩
  · have hc := chance_pos hp hu A (H:=H) (Y:=∅)
      (fun E he h => (hb E he).1.ne_empty (subset_empty.mp h))
    rw [←exp_log hc,exp_le_exp]
    linarith only [hm,section_cost hs hp hu hb]
  intro X Y hy hx
  obtain ⟨h,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_powerset.mpr (hy.trans (mem_powerset.mp h)),
    he.trans (chance_mono hp hu A H hy)⟩

theorem good_bound (hp : 0 < p) (hu : p < 1) (A B : Finset V) (H : Graph V)
    (M : ℝ) (Y : Finset V) :
    M * (chance A p H Y - chance A p H Y * Erasure.mark (good A B p H M) (Y ∩ B)) ≤
      chance A p H Y * (-log (chance A p H Y)) := by
  rcases (chance_nn hp hu A H Y).eq_or_lt with hc|hc
  · simp [←hc]
  unfold Erasure.mark
  split
  next =>
    rw [mul_one,sub_self,mul_zero]
    exact mul_nonneg hc.le (neg_nonneg.mpr (log_nonpos hc.le (chance_one hp hu _ _ _)))
  next hh =>
    have he : chance A p H (Y ∩ B) < exp (-M) := by
      by_contra! h
      exact hh (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,h⟩)
    have h₀ := log_lt_log hc ((chance_mono hp hu A H inter_subset_left).trans_lt he)
    rw [log_exp] at h₀
    rw [mul_zero,sub_zero,mul_comm M]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le

theorem good_hit (hp : 0 < p) (hu : p < 1) (hb : Based H W) (hs : A ⊆ W)
    (hd : Disjoint B A) (hm : 0 < M) (he : clock p * deficit W p H A ≤ M * η) :
    chance W p H ∅ * (1-η) ≤ hit W p H B (good A B p H M) := by
  have ht := (Vertex.avg_le (W:=W \ A) (strict_ray hp).le (ray_lt hu).le
    (fun Y _ => good_bound hp hu A B H M Y)).trans (average_cost hs hp hu hb)
  rw [Vertex.avg_scale,Vertex.avg_minus,joined hs,←hit_far hs hd] at ht
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht,mul_le_mul_of_nonneg_left he (initial_pos hp hu hb).le]

end
end Flagship.Containers.Routing.Fibers

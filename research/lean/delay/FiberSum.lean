import FiberDyad

/-!
# Combining a finite number of probability levels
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

theorem mesh_sum (n : ℕ) : ∑ j ∈ range n, mesh (j+4) ≤ 1/8 := by
  have he : (∑ j ∈ range n, mesh (j+4)) + 2*mesh (n+4) = 1/8 := by
    induction n with
    | zero => norm_num [mesh]
    | succ n ih =>
      rw [sum_range_succ,show n+1+4 = n+4+1 by omega,next_mesh (n+4)]
      linarith only [ih]
  linarith only [he,mesh_pos (n+4)]

omit [DecidableEq V] in
theorem enough_set (U : Finset V) (a : V → ℝ) (ha : ∀ i ∈ U, 0 ≤ a i)
    (hu : ∀ i ∈ U, a i ≤ 7/10) :
    ∃ n : ℕ, ∀ m ≥ n, ∑ i ∈ U, a i^96 ≤ ∑ j ∈ range m, ∑ i ∈ U, gain (a i) j := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,fun m _ => by simp⟩
  | @insert i U hi ih =>
    obtain ⟨n,hn⟩ := ih (fun v hv => ha v (mem_insert_of_mem hv))
      (fun v hv => hu v (mem_insert_of_mem hv))
    obtain ⟨k,hk⟩ := enough (ha i (mem_insert_self _ _)) (hu i (mem_insert_self _ _))
    refine ⟨max n k,fun m hm => ?_⟩
    simp only [sum_insert hi,sum_add_distrib]
    exact add_le_add (hk m (by omega)) (hn m (by omega))

omit [DecidableEq V] in
theorem gain_count (U : Finset V) (a : V → ℝ) (j : ℕ) :
    (∑ i ∈ U, gain (a i) j) =
      3*mesh (j+4)^12*(U.filter fun i => 6*mesh (j+4) ≤ a i).card := by
  rw [mul_comm,←nsmul_eq_mul,←sum_const,sum_filter]
  rfl

theorem gain_one (hc : 0 ≤ x) (hη : 0 < η) (hu : η ≤ 1)
    (hh : 3*η^7*a-2*(b+1)/η^4 ≤ x) :
    3*η^12*a ≤ η*(x+2*(b+1)) := by
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ η^5 by positivity)
  rw [mul_sub,show η^5*(2*(b+1)/η^4) = η*(2*(b+1)) by field_simp] at hm
  have he : η^5 ≤ η := pow_le_of_le_one hη.le hu (by decide : (5:ℕ) ≠ 0)
  linarith only [hm,mul_le_mul_of_nonneg_right he hc]

omit [DecidableEq V] in
theorem combined (U : Finset V) (a : V → ℝ)
    (ha : ∀ i ∈ U, 0 ≤ a i) (hu : ∀ i ∈ U, a i ≤ 7/10)
    (hb : 0 ≤ b) (hc : 0 ≤ x)
    (hh : ∀ j, (∑ i ∈ U, gain (a i) j) ≤ mesh (j+4)*(x+2*(b+1))) :
    ∑ i ∈ U, a i^96 ≤ x + (b+1)/4 := by
  obtain ⟨n,hn⟩ := enough_set U a ha hu
  apply (hn n le_rfl).trans
  apply (sum_le_sum (fun j _ => hh j)).trans
  rw [←sum_mul]
  linarith only [hc,mul_le_mul_of_nonneg_right (mesh_sum n)
    (show 0 ≤ x+2*(b+1) by positivity)]

end
end Flagship.Containers.Routing.Fibers

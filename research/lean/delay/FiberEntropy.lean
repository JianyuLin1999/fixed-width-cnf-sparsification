import FiberChance

/-!
# An entropy bound for the cost of a section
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

open WeightedCells (part incident part_insert)

theorem chance_insert (hi : i ∉ W) (p : ℝ) (H : Graph V) (Y : Finset V) :
    chance (insert i W) p H Y =
      (1-p)*chance W p H Y + p*chance W p H (insert i Y) := by
  unfold chance
  rw [Vertex.avg_insert hi]
  simp only [ray_apply,insert_union,union_insert]

theorem chance_erase (hi : i ∈ W) (p : ℝ) (H : Graph V) (Y : Finset V) :
    chance W p H (insert i Y) = chance (W.erase i) p H (insert i Y) := by
  conv_lhs => rw [←insert_erase hi,chance_insert (notMem_erase _ _)]
  rw [insert_idem]
  ring

theorem normalizer (hu : p < 1) :
    exp (clock p)*(1-p) = 1 ∧ exp (clock p)*p = odds (clock p) := by
  have he : exp (clock p)*(1-p) = 1 := by
    rw [←clock_exp hu,←exp_add,add_neg_cancel,exp_zero]
  exact ⟨he,by linarith [odds_one (clock p)]⟩

theorem chance_part (hu : p < 1) (H : Graph V) (W Y : Finset V) :
    part (fun _ => 1) (clock p) H Y W =
      exp (W.card*clock p)*chance W p H Y := by
  induction W using Finset.induction_on generalizing Y with
  | empty => simp [part,Profile.line,chance]
  | @insert i W hi ih =>
    rw [part_insert hi,chance_insert hi,ih,ih,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,exp_add,mul_one]
    obtain ⟨h₁,h₂⟩ := normalizer hu
    rw [mul_assoc,mul_add,←mul_assoc _ (1-p),←mul_assoc _ p,h₁,h₂]
    ring

theorem log_section (hp : 0 < p) (hu : p < 1) (H : Graph V) (U Y : Finset V) :
    chance U p H Y * (-log (chance U p H Y)) ≤
      clock p * ∑ i ∈ U, (chance U p H Y - chance U p H (insert i Y)) := by
  rcases (chance_nn hp hu U H Y).eq_or_lt with h|h
  · conv_lhs => rw [←h,zero_mul]
    exact mul_nonneg (clock_pos hp hu).le
      (sum_nonneg fun i _ => sub_nonneg.mpr (chance_mono hp hu _ _ (subset_insert i Y)))
  have he := WeightedCells.entropy (w:=fun _ => 1) (fun _ => zero_le_one)
    (clock_pos hp hu) H Y U
  have hf : (∑ i ∈ U, incident (fun _ => 1) (clock p) H Y U i) =
      exp (U.card*clock p) * (clock p * ∑ i ∈ U, chance U p H (insert i Y)) := by
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [incident,chance_part hu,chance_erase hi,mul_one,card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one,sub_mul,one_mul,exp_sub]
    field_simp
  rw [hf,chance_part hu,log_mul (exp_pos _).ne' h.ne',log_exp,mul_assoc] at he
  have hg := le_of_mul_le_mul_left he (exp_pos _)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [hg]

end
end Flagship.Containers.Routing.Fibers

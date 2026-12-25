import EdgeBlocks
import EdgeExact

/-!
# All equality cases at positive time
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

open scoped FinsetFamily
variable {L R : Finset V} {n : ℕ}

theorem block_cost (hw : ∀ v, 0 < w v) (hs : Disjoint L R)
    (hl : ∑ v ∈ L, w v = 1) (hr : ∑ v ∈ R, w v = 1) :
    Costly (singles L ⊻ singles R) w 1 := by
  have hh := joined_cert hs (sites_rank L) (sites_rank R) hw
    (sites_cert hw zero_le_one le_rfl hl.ge) (sites_cert hw zero_le_one le_rfl hr.ge) zero_le_one
  rw [one_mul] at hh
  exact lower hw fun _ h => affordable (joined_rank hs (sites_rank L) (sites_rank R)) hh h

theorem block_law (ht : 0 ≤ t) (hs : Disjoint L R)
    (hl : ∑ v ∈ L, w v = 1) (hr : ∑ v ∈ R, w v = 1) :
    survive (singles L ⊻ singles R) (L ∪ R) w t = exp (-(t-rebate t)) := by
  have h := occurs hs (sites_rank L) (sites_rank R) w t
  rw [all_single,all_single,hl,hr,mul_one] at h
  rw [pair_curve ht]
  linarith only [h]

theorem Blocks.exact_law (h : Blocks w W H n) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) :
    ranked H W 2 ∧ Costly H w n ∧ tight H W w t n := by
  induction h with
  | empty U =>
    rw [Nat.cast_zero]
    refine ⟨fun _ h => by simp at h,zero_cost hw _,?_⟩
    have he : okay (∅ : Graph V) = fun _ => 1 := by funext X; simp [okay,Legal]
    simp [tight,survive,he,Profile.fixed]
  | @add U L R G n rest hs hf hl hr ih =>
    obtain ⟨hb,hc,he⟩ := ih
    have ha := joined_rank hs (sites_rank L) (sites_rank R)
    refine ⟨disjoint_rank ha hb,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one,add_comm]
      exact disjoint_cost ha.base hb.base hf (block_cost hw hs hl hr) hc hw
    unfold tight at *
    rw [disjoint_law ha.base hb.base hf,he,block_law ht hs hl hr,←exp_add]
    push_cast
    congr 1
    ring

theorem curve_pos (ht : 0 < t) : 0 < t - rebate t := by
  apply sub_pos.mpr
  exact (rebate_hi ht.le).trans_lt (div_lt_self ht (by linarith))

/-- Equality at even one positive time forces an integer price and exactly
one unit of weight on each side of every nontrivial component. -/
theorem equality (hr : ranked H W 2) (hw : ∀ v, 0 < w v) (ht : 0 < t) :
    (Costly H w T ∧ survive H W w t = exp (-((t-rebate t)*T))) ↔
      ∃ n : ℕ, T = n ∧ Blocks w W H n := by
  constructor
  · rintro ⟨hc,he⟩
    have h : tight H W w t T := he
    obtain ⟨ho,hd,hp⟩ := h.local_form hr hw ht hc
    obtain ⟨n,hn⟩ := split_blocks hr ho hd hp
    have h' := (hn.exact_law hw ht.le).2.2
    unfold tight at h'
    exact ⟨n,mul_left_cancel₀ (curve_pos ht).ne'
      (neg_injective (exp_injective (he.symm.trans h'))),hn⟩
  rintro ⟨n,rfl,h⟩
  exact (h.exact_law hw ht.le).2

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

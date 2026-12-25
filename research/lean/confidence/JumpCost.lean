import JumpComparison
import JumpPrivate
import JumpShared

/-!
# The column of least private mass gives a saving
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {C : I → Finset V} {o : I}

theorem low_bill (ho : o ∈ L) (hw : ∀ v, 0 < w v) (hk : L.card = r+1)
    (hm : ∀ i ∈ L, mass w (C i) = T)
    (hc : ∀ i ∈ L.erase o, mass w (C i ∩ C o) ≤ T-1)
    (ha : 0 < mass w (own L C o)) (hu : ∀ i ∈ L, mass w (own L C o) ≤ mass w (own L C i))
    (ht : (r:ℝ)*(T-1) ≤ T) :
    bill (L.erase o) w (own L C) (jointly L C o) ∅ < 1 := by
  let d (i : I) := T-1-mass w (C i ∩ C o)
  have hs : ∑ i ∈ L.erase o, d i ≤ mass w (own L C o) := by
    have hb := shared_bound hw (L.erase o) C (C o)
    have hf := mass_split (C o) ((L.erase o).biUnion C) w
    rw [hm _ ho] at hf
    unfold d own
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem ho,hk,Nat.add_sub_cancel]
    linarith
  refine jump_compare (A:=jointly L C o) (u:=fun i => mass w (own L C i)) hw ha
    (fun i hi => hu i (mem_of_mem_erase hi)) (fun i hi => sub_nonneg.mpr (hc i hi))
      hs ?_ ?_ ?_ (bill_last hw _ _ _)
  · intro i hi
    rw [joint_mass _ ho hi,hm _ (mem_of_mem_erase hi)]
    ring
  · intro i hi v hv
    exact joint_old (mem_of_mem_erase hi) hv
  intro i hi S hS
  exact bill_step hw (sites _ _ _) hi (fun h => notMem_erase _ _ (hS h))
    (ha.trans_le (hu _ (mem_of_mem_erase hi)))

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset

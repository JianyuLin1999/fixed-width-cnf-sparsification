import FiberSum
import FiberLevel

/-!
# The availability inequality with a size-independent error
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

theorem outside (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hu : p < 1)
    (hs : A ⊆ W) (ha : ∀ i ∈ W \ A, avail W p H i ≤ 7/10) :
    (∑ i ∈ W \ A, avail W p H i ^ 96) ≤
      spare W p q T + 2/clock p - A.card + 3*deficit W p H A + (deficit W p H A+1)/4 := by
  have hp := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  have hb := deficit_nn hp hu hr.base A
  have hl := clock_pos hp hu
  have hn : 0 ≤ spare W p q T + 2/clock p - A.card + 3*deficit W p H A := by
    linarith only [baseline hr ht hq hh hu hs,show 0 ≤ 2/clock p by positivity]
  apply combined _ _ (fun i _ => avail_nn hp hu _ _ i) ha hb hn
  intro j
  let B := (W \ A).filter fun i => 6*mesh (j+4) ≤ avail W p H i
  have hB : B ⊆ W \ A := filter_subset _ _
  have he := one_level hr ht hq hh hu hs (hB.trans sdiff_subset)
    (disjoint_sdiff_self_left.mono_left hB) (by omega : 4 ≤ j+4)
    (fun _ h => (mem_filter.mp h).2)
  rw [gain_count]
  apply gain_one hn (mesh_pos _) (by linarith [mesh_small (show 4 ≤ j+4 by omega)])
  change 3*mesh (j+4)^7*B.card-2*(deficit W p H A+1)/mesh (j+4)^4 ≤ _
  linarith only [he,hb]

theorem raw (hr : ranked H W r) (ht : Heavy q T H)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hu : p < 1) :
    (∑ i ∈ W, avail W p H i ^ 96) ≤ spare W p q T + 2/clock p + 1/4 := by
  let A := W.filter fun i => 7/10 ≤ avail W p H i
  have hp := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  have ha : A ⊆ W := filter_subset _ _
  have he := outside hr ht hq hh hu ha (by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hi,h⟩)))
  have hf : (∑ i ∈ A, avail W p H i ^ 96) ≤ A.card - (13/4)*deficit W p H A := by
    have hv := sum_le_sum (s:=A) (fun i hi =>
      high_power (mem_filter.mp hi).2 (avail_le hp hu hr.base i))
    simpa only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,deficit] using hv
  rw [←sum_sdiff ha]
  linarith only [he,hf]

end
end Flagship.Containers.Routing.Fibers

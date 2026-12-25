import BendPaths

/-!
# Forcing a prescribed trace in a legal sample
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

variable {A B : Finset V}

def traceOn (H : Graph V) (S A X : Finset V) :=
  if X ∩ S = A then okay H X else 0

theorem trace_nn (H : Graph V) (S A X : Finset V) : 0 ≤ traceOn H S A X := by
  unfold traceOn
  split <;> [exact ok_nn _ _; exact le_rfl]

theorem restrict_law (hw : ∀ i, 0 < w i) (ht : 0 ≤ t)
    (hb : B ⊆ W) (H : Graph V) : survive H W w t ≤ survive H (W \ B) w t := by
  have hd : Disjoint B (W \ B) := disjoint_sdiff_self_right
  unfold survive
  conv_lhs => rw [←union_sdiff_of_subset hb,Profile.blocks hd]
  conv_rhs => rw [←Profile.fixed B w t (mean _ _ _ _)]
  refine Profile.monotone ht (fun i _ => (hw i).le) fun X _ =>
    Profile.monotone ht (fun i _ => (hw i).le) fun Y _ => ?_
  by_cases h : Legal H (X ∪ Y)
  · simp [okay,h,h.mono subset_union_right]
  rw [okay,if_neg h]
  exact ok_nn _ _

theorem force_trace (hw : ∀ i, 0 < w i) (ht : 0 ≤ t) (ha : A ⊆ S) (hs : S ⊆ B) (hb : B ⊆ W)
    (hl : ∀ Y ⊆ W \ B, Legal H Y → Legal H (A ∪ Y)) :
    exp (-(t * ∑ i ∈ B, w i)) * Profile.line w t A * survive H W w t ≤
      mean W w t (traceOn H S A) := by
  have hd : Disjoint B (W \ B) := disjoint_sdiff_self_right
  have hn := line_nn ht (W:=B) (fun i _ => (hw i).le) (ha.trans hs)
  have hf (X) : 0 ≤ mean (W \ B) w t (fun Y => traceOn H S A (X ∪ Y)) := by
    rw [←Profile.fixed (W \ B) w t 0]
    exact Profile.monotone ht (fun i _ => (hw i).le) fun _ _ => trace_nn _ _ _ _
  have hk : survive H W w t ≤ mean (W \ B) w t (fun Y => traceOn H S A (A ∪ Y)) := by
    refine (restrict_law hw ht hb H).trans
      (Profile.monotone ht (fun i _ => (hw i).le) fun Y hy => ?_)
    by_cases he : Legal H Y
    · have hx : (A ∪ Y) ∩ S = A := by
        rw [union_inter_distrib_right,inter_eq_left.mpr ha,
          disjoint_iff_inter_eq_empty.mp (hd.mono hs hy).symm,union_empty]
      simp [traceOn,hx,okay,he,hl Y hy he]
    rw [okay,if_neg he]
    exact trace_nn _ _ _ _
  conv_rhs => rw [←union_sdiff_of_subset hb,Profile.blocks hd,mean]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hk hn).trans ?_) (exp_pos _).le
  exact single_le_sum (f:=fun X => Profile.line w t X *
    mean (W \ B) w t (fun Y => traceOn H S A (X ∪ Y)))
      (fun X hx => mul_nonneg (line_nn ht (fun i _ => (hw i).le)
        (mem_powerset.mp hx)) (hf X)) (mem_powerset.mpr (ha.trans hs))

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap

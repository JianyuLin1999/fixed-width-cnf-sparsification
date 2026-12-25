import JumpMargin
import JumpCharge

/-!
# A strict bound for the cost of a shared hit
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
theorem jump_compare {A : I → Finset V} {d : I → ℝ} (hw : ∀ v, 0 < w v)
    (ha : 0 < a) (hu : ∀ i ∈ L, a ≤ u i)
    (hd : ∀ i ∈ L, 0 ≤ d i) (hs : ∑ i ∈ L, d i ≤ a)
    (hb : ∀ i ∈ L, mass w (A i) = 1 - u i + d i)
    (hk : ∀ i ∈ L, ∀ v ∈ A i, ∃ j ∈ L.erase i, v ∈ A j)
    (hc : ∀ i ∈ L, ∀ S ⊆ L.erase i, f S ≤ charge w A i S + u i*f (insert i S))
    (he : f L = 0) : f ∅ < 1 := by
  let g (t : ℝ) := mix L u f t - shield a t * area L u t
  have der (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt g (speed L u f t - (-a / (line a t)^2 * area L u t +
        shield a t * slope L u t)) t :=
    (mix_deriv _ _ _ _).sub ((shield_deriv ha ht).fun_mul (total_deriv L u t))
  have hm : StrictMonoOn g (Set.Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (der t ht).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have ht' := Set.Ioo_subset_Icc_self ht
    rw [(der t ht').deriv,sub_pos]
    exact (margin (b:=fun i => mass w (A i)) ha hu hd hs hb ht).trans_le
      (speed_floor hw ha hu ht' hk hc)
  have hh := hm (Set.left_mem_Icc.mpr (zero_le_one' ℝ))
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp only [g,mix_zero,mix_one,he,shield,area,line] at hh
  simpa using hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset

import PeakPulse

/-!
# Avoiding all selected singleton sites
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem unmarked (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : S ⊆ W) (hH : H ⊆ K) :
    survive K W w t ≤ Real.exp (-(t*∑ v ∈ S, w v))*survive (outside H S) (W \ S) w t +
      mean W w t (uses_site K S) := by
  let f := fun X => 1*okay K X + (-1)*uses_site K S X
  have hx : mean W w t f = survive K W w t - mean W w t (uses_site K S) := by
    unfold f
    rw [Profile.linear,survive];ring
  rw [←sub_le_iff_le_add,←hx]
  have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
  have hm := Profile.missing (show S ⊆ S from Subset.rfl) w t
  rw [←union_sdiff_of_subset hs,Profile.blocks hd]
  have hfix : (S ∪ W \ S) \ S = W \ S := by rw [union_sdiff_of_subset hs]
  rw [hfix]
  rw [←hm,mul_comm,←Profile.times]
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro X _
  by_cases h : Disjoint S X
  · rw [if_pos h,mul_one]
    refine le_trans ?_ (project hw ht (X:=X) (H:=K) ?_)
    · apply Profile.monotone ht (fun v _ => (hw v).le)
      intro Y hy
      simp [f,uses_site,disjoint_union_right.mpr ⟨h,hd.mono_right hy⟩]
    intro Y _ hl E he hE
    exact hl E (hH (mem_filter.mp he).1) (hE.trans subset_union_right)
  rw [if_neg h,mul_zero,←Profile.fixed (W \ S) w t 0]
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro Y _
  simp [f,uses_site,disjoint_union_right,h]

end
end Flagship.Containers.Routing.Precision

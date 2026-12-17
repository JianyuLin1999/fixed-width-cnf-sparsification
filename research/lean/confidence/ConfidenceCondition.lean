import ConfidencePrivate
import ConfidenceRaise

/-!
# Conditioning on the entire set of exposed singleton sites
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

theorem project (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hp : ∀ Y ⊆ U, Legal H (X ∪ Y) → Legal A Y) :
    mean U w t (fun Y => okay H (X ∪ Y)) ≤ survive A U w t := by
  apply Profile.monotone ht (fun v _ => (hw v).le)
  intro Y hy
  by_cases h : Legal H (X ∪ Y)
  · simp [okay,h,hp _ hy h]
  unfold okay
  rw [if_neg h]
  split <;> norm_num

theorem invokes (hv : v ∈ X) (h : Legal H (X ∪ Y)) :
    Legal (branch H S v) Y := by
  intro F hf hfy
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  apply h E (mem_filter.mp he).1
  intro u hu
  by_cases heq : u = v
  · subst u
    exact mem_union_left _ hv
  exact mem_union_right _ (hfy (mem_erase.mpr ⟨heq,hu⟩))

theorem mixture (hw : ∀ v, 0 < w v) (ht : 0 ≤ t) (hs : S ⊆ W)
    (ha : survive (outside H S) (W \ S) w t ≤ a)
    (hb : ∀ v ∈ S, survive (branch H S v) (W \ S) w t ≤ b) :
    survive H W w t ≤ Real.exp (-(t*∑ v ∈ S, w v)) * a +
      (1-Real.exp (-(t*∑ v ∈ S, w v))) * b := by
  have hd : Disjoint S (W \ S) := disjoint_sdiff_self_right
  unfold survive
  rw [← union_sdiff_of_subset hs, Profile.blocks hd]
  let g (X : Finset V) := if Disjoint S X then (1:ℝ) else 0
  apply le_trans (b:=mean S w t (fun X => (a-b)*g X + 1*b))
  · refine Profile.monotone ht (fun v _ => (hw v).le) ?_
    intro X _
    by_cases h : Disjoint S X
    · simp only [g,h,if_true,mul_one,one_mul,sub_add_cancel]
      refine le_trans (project hw ht ?_) ha
      intro Y _ hY E he hE
      exact hY E (mem_filter.mp he).1 (hE.trans subset_union_right)
    obtain ⟨v,hs',hv⟩ := not_disjoint_iff.mp h
    simp only [g,h,if_false,mul_zero,one_mul,zero_add]
    exact (project hw ht (fun _ _ hY => invokes hv (S:=S) hY)).trans (hb v hs')
  · rw [Profile.linear,Profile.fixed]
    have he : mean S w t g = Real.exp (-(t*∑ v ∈ S, w v)) := Profile.missing Subset.rfl w t
    rw [he];apply le_of_eq;ring

end
end Flagship.Containers.Routing.Precision

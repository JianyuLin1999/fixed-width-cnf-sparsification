import ProfileEstimate
import HalfCompression

/-!
# A nonuniform selection of copies of each vertex
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Half
variable {Z : Finset (V × Fin m)}

def cut (Z : Finset (V × Fin m)) (S : Finset V) :=
  Z.filter (fun a => a.1 ∈ S)

theorem row_mass (Z : Finset (V × Fin m)) (q : ℝ) (v : V) :
    (∑ _ ∈ cut Z {v}, q) = quote q Z v := by
  have he : cut Z {v} = (fibre Z v).image (Prod.mk v) := by
    ext ⟨u,i⟩
    by_cases h : u = v
    · subst u; simp [cut,fibre]
    simp [cut,fibre,h,Ne.symm h]
  rw [he,sum_const,nsmul_eq_mul,card_image_of_injective _ (fun _ _ h => by simpa using h),
    quote,mul_comm]

theorem new_row (Z : Finset (V × Fin m)) (q t : ℝ) (v : V) (Y : Finset (V × Fin m))
    (f : Finset V → ℝ) :
    mean (cut Z {v}) (fun _ => q) t (fun X => f (downstairs (Y ∪ X))) =
      exp (-(t * quote q Z v)) * f (downstairs Y) +
        (1-exp (-(t * quote q Z v))) * f (insert v (downstairs Y)) := by
  let S := cut Z {v}
  let g (X : Finset (V × Fin m)) : ℝ := if Disjoint S X then 1 else 0
  have hg : mean S (fun _ => q) t g = exp (-(t*quote q Z v)) := by
    rw [←row_mass]
    exact Profile.missing Subset.rfl _ _
  have hh (X) (hx : X ⊆ S) :
      f (downstairs (Y ∪ X)) =
        (f (downstairs Y)-f (insert v (downstairs Y))) * g X + f (insert v (downstairs Y))*1 := by
    rcases eq_empty_or_nonempty X with h|h
    · subst X; simp [g]
    obtain ⟨p,hp⟩ := h
    have hn : ¬ Disjoint S X := not_disjoint_iff.mpr ⟨p,hx hp,hp⟩
    have he : X.image Prod.fst = {v} := by
      refine Subset.antisymm (image_subset_iff.mpr (fun _ hu => (mem_filter.mp (hx hu)).2)) ?_
      have hs : p.1 = v := mem_singleton.mp (mem_filter.mp (hx hp)).2
      exact singleton_subset_iff.mpr (mem_image.mpr ⟨p,hp,hs⟩)
    simp [downstairs,image_union,he,g,hn]
  rw [Profile.same hh _ _,Profile.linear,hg,fixed]
  ring

end
end Flagship.Containers.Routing.Precision.Spectrum

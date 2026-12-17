import ConfidenceSites

/-!
# An exclusive link has price at least one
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

def lift_at (A : Graph V) (v : V) := A.image (insert v)

theorem lift_bound (hw : ∀ v, 0 < w v) (ha : Covers A (branch H S v)) :
    Fragments.price w (lift_at A v) ≤ w v * Fragments.price w A := by
  unfold Fragments.price lift_at
  apply le_trans (sum_image_le_of_nonneg (fun u _ => prod_nonneg
    (fun z _ => (hw z).le)))
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun F hf => ?_
  obtain ⟨Z,hz,hs⟩ := (ha.2 F hf).2
  obtain ⟨E,_,rfl⟩ := mem_image.mp hz
  exact prod_insert (fun h => notMem_erase v E (hs h))

theorem replace (hg : Covers G H) (hv : v ∈ sites G W)
    (ha : Covers A (branch H (sites G W) v)) :
    Hits (G.erase {v} ∪ lift_at A v) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hfe⟩ := hg.1 E he
    by_cases h : F = {v}
    · subst F
      have hu : v ∈ E := singleton_subset_iff.mp hfe
      by_cases h' : E ∩ sites G W = {v}
      · obtain ⟨I,hi,hie⟩ := ha.1 (E.erase v)
          (mem_image.mpr ⟨E,mem_filter.mpr ⟨he,h'⟩,rfl⟩)
        exact ⟨insert v I,mem_union_right _ (mem_image_of_mem _ hi),
          insert_subset hu (hie.trans (erase_subset v E))⟩
      have hh : ¬ E ∩ sites G W ⊆ {v} := fun he' => h'
        (Subset.antisymm he' (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu,hv⟩)))
      obtain ⟨u,h₁,h₂⟩ := not_subset.mp hh
      obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
      exact ⟨{u},mem_union_left _ (mem_erase.mpr
        ⟨fun eq => h₂ (eq ▸ mem_singleton_self _),(mem_filter.mp h₄).2⟩),
          singleton_subset_iff.mpr h₃⟩
    exact ⟨F,mem_union_left _ (mem_erase.mpr ⟨h,hf⟩),hfe⟩
  intro F hf
  rcases mem_union.mp hf with h|h
  · exact (hg.2 _ (mem_erase.mp h).2).1
  obtain ⟨I,_,rfl⟩ := mem_image.mp h
  exact insert_nonempty _ _

theorem private_cost (hw : ∀ v, 0 < w v) (hg : Covers G H)
    (ho : Costly H w (Fragments.price w G)) (hv : v ∈ sites G W) :
    Costly (branch H (sites G W) v) w 1 := by
  apply lower hw
  intro A ha
  have h := (ho _ (replace hg hv ha)).trans (union_bill hw _ _)
  have hh := lift_bound hw ha
  have he := add_sum_erase G (fun E => ∏ v ∈ E, w v) (mem_filter.mp hv).2
  rw [prod_singleton] at he
  apply le_of_mul_le_mul_left _ (hw v)
  unfold Fragments.price at *
  linarith

end
end Flagship.Containers.Routing.Precision

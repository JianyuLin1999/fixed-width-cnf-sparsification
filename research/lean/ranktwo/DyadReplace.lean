import DyadGround

/-!
# Replacing any group of singleton tests by incident pairs
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

def newPairs (H : Graph V) (W S : Finset V) (v : V) :=
  ((adj H W v) \ S).image (fun u => ({v,u} : Finset V))

theorem new_cost (ho : Loopless H) (w : V → ℝ) (W S : Finset V) (v : V) :
    Fragments.price w (newPairs H W S v) =
      w v * ∑ y ∈ adj H W v \ S, w y := by
  unfold Fragments.price newPairs
  rw [sum_image, Finset.mul_sum]
  · exact sum_congr rfl fun _ hy => prod_pair (distinct ho (mem_sdiff.mp hy).1)
  intro a ha b hb h
  change ({v,a} : Finset V) = {v,b} at h
  have hab : a ∈ ({v,b} : Finset V) := h ▸ (show a ∈ ({v,a} : Finset V) by simp)
  exact mem_singleton.mp ((mem_insert.mp hab).resolve_left
    (distinct ho (mem_sdiff.mp ha).1).symm)

theorem union_le (hw : ∀ v, 0 < w v) (g : V → Graph V) (B : Finset V) :
    Fragments.price w (B.biUnion g) ≤ ∑ v ∈ B, Fragments.price w (g v) := by
  induction B using Finset.induction_on with
  | empty => simp [Fragments.price]
  | @insert v B hv ih =>
    rw [biUnion_insert, sum_insert hv]
    exact (union_bill hw _ _).trans (add_le_add le_rfl ih)

theorem recover_sites (hr : ranked H W 2) (ho : Loopless H)
    (hg : Hits G H) (hS : singles S ⊆ G) (_hb : B ⊆ S) :
    Hits ((G \ singles B) ∪ B.biUnion (newPairs H W (S \ B))) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hfe⟩ := hg.1 E he
    by_cases h : F ∈ singles B
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := pair_of_mem hr ho he (singleton_subset_iff.mp hfe)
      by_cases hh : u ∈ S \ B
      · have hu' := mem_sdiff.mp hh
        refine ⟨{u},mem_union_left _ (mem_sdiff.mpr
          ⟨hS (mem_image_of_mem _ hu'.1),?_⟩),by simp⟩
        simpa [singles] using hu'.2
      exact ⟨_,mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_image_of_mem
        (fun i => ({v,i} : Finset V)) (mem_sdiff.mpr ⟨hu,hh⟩)⟩),Subset.rfl⟩
    exact ⟨F,mem_union_left _ (mem_sdiff.mpr ⟨hf,h⟩),hfe⟩
  intro F hf
  rcases mem_union.mp hf with hf|hf
  · exact hg.2 F (mem_sdiff.mp hf).1
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hf
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact insert_nonempty _ _

theorem replace_sites (hr : ranked H W 2) (ho : Loopless H)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T)
    (hg : Hits G H) (hS : singles S ⊆ G) (hb : B ⊆ S) :
    ∑ v ∈ B, w v ≤ Fragments.price w G - T +
      ∑ v ∈ B, w v * ∑ y ∈ adj H W v \ (S \ B), w y := by
  have hsub : singles B ⊆ G := (image_mono (fun v => ({v} : Finset V)) hb).trans hS
  have he : Fragments.price w (G \ singles B) + Fragments.price w (singles B) =
      Fragments.price w G := sum_sdiff hsub
  rw [sites_price] at he
  have hh := (hc _ (recover_sites hr ho hg hS hb)).trans
    ((union_bill hw _ _).trans (add_le_add le_rfl (union_le hw _ _)))
  simp_rw [new_cost ho] at hh
  linarith

end
end Flagship.Containers.Routing.Precision.Dyad

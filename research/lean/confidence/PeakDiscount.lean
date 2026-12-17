import ConfidenceSharp
import ConfidenceStability

/-!
# Discounting just the cost of one-point tests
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

def adjusted (W : Finset V) (w : V → ℝ) (α : ℝ) (G : Graph V) :=
  Fragments.price w G - α * ∑ v ∈ sites G W, w v

def Best (H : Graph V) (W : Finset V) (w : V → ℝ) (α : ℝ) (G : Graph V) :=
  Covers G H ∧ ∀ A, Covers A H → adjusted W w α G ≤ adjusted W w α A

theorem minimize (hb : Based H W) (w : V → ℝ) (α : ℝ) :
    ∃ G, Best H W w α G := by
  have hh : Covers H H :=
    ⟨fun E he => ⟨E,he,Subset.rfl⟩,fun E he => ⟨(hb _ he).1,E,he,Subset.rfl⟩⟩
  have hm (G : Graph V) (hg : Covers G H) :
      G ∈ W.powerset.powerset.filter (fun A => Covers A H) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hg⟩
    intro F hf
    obtain ⟨E,he,hfe⟩ := (hg.2 _ hf).2
    exact mem_powerset.mpr (hfe.trans (hb E he).2)
  obtain ⟨G,hg,hmin⟩ := exists_min_image _ (adjusted W w α) ⟨H,hm H hh⟩
  exact ⟨G,(mem_filter.mp hg).2,fun A hA => hmin A (hm A hA)⟩

theorem exchange_site (hg : Covers G H) (hv : v ∈ sites G W)
    (ha : Covers A (branch H (sites G W) v)) :
    Covers (G.erase {v} ∪ lift_at A v) H := by
  have ht := replace hg hv ha
  refine ⟨ht.1,fun F hf => ⟨ht.2 F hf,?_⟩⟩
  rcases mem_union.mp hf with h|h
  · exact (hg.2 _ (mem_erase.mp h).2).2
  obtain ⟨D,hd,rfl⟩ := mem_image.mp h
  obtain ⟨Z,hz,hs⟩ := (ha.2 D hd).2
  obtain ⟨E,he,rfl⟩ := mem_image.mp hz
  obtain ⟨hh,hv'⟩ := mem_filter.mp he
  have hu : v ∈ E ∩ sites G W := by rw [hv'];simp
  exact ⟨E,hh,insert_subset (mem_inter.mp hu).1 (hs.trans (erase_subset v E))⟩

theorem kept_sites (w : V → ℝ) (hw : ∀ v, 0 < w v) (hv : v ∈ sites G W)
    (A : Graph V) :
    (∑ u ∈ sites G W, w u) ≤ w v + ∑ u ∈ sites (G.erase {v} ∪ A) W, w u := by
  conv_lhs => rw [←add_sum_erase _ _ hv]
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => (hw u).le))
  intro u hu
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  obtain ⟨hu,h₁⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,mem_union_left _ (mem_erase.mpr ⟨by simpa using hne,h₁⟩)⟩

end
end Flagship.Containers.Routing.Precision

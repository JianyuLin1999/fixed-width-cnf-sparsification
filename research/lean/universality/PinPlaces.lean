import PinJoint
import RootNet

/-!
# One pinned placement for each allowed image
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

theorem put_on (ho : o₀ ∈ W) (hv : v ∈ Z) (hc : W.card = Z.card) :
    ∃ f ∈ places W o₀ {v} univ, W.image f = Z := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq W Z hc
  rw [map_eq_image] at hσ
  change W.image σ = Z at hσ
  have h₁ : σ o₀ ∈ Z := hσ ▸ mem_image_of_mem σ ho
  let g := (Equiv.swap (σ o₀) v) ∘ σ
  let f := cutMap o₀ W g
  have hi : Set.InjOn f W :=
    ((Equiv.swap (σ o₀) v).injective.comp σ.injective).injOn.congr (fun _ hx => (cut_at hx _ _).symm)
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,hi,?_,fun _ _ _ => mem_univ _,
    fun _ hx => if_neg hx⟩,?_⟩
  · exact mem_singleton.mpr ((cut_at ho o₀ g).trans (Equiv.swap_apply_left _ _))
  refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hi,hc])
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  rw [show f x = (Equiv.swap (σ o₀) v) (σ x) from cut_at hx o₀ g]
  by_cases h : σ x = σ o₀
  · rwa [h,Equiv.swap_apply_left]
  by_cases h' : σ x = v
  · rwa [h',Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h h',←hσ]
  exact mem_image_of_mem _ hx

def selected (W : Finset (Fin n)) (o₀ v : Fin n) (𝒜 : Host n) :=
  (places W o₀ {v} univ).filter fun f => W.image f ∈ 𝒜

theorem placements (ho : o₀ ∈ W) (hs : 𝒜 ⊆ above W.card {v}) :
    𝒜.card ≤ (selected W o₀ v 𝒜).card := by
  refine card_le_card_of_surjOn (fun f => W.image f) ?_
  intro Z hZ
  obtain ⟨hc,hv⟩ := above_iff.mp (hs hZ)
  obtain ⟨f,hf,he⟩ := put_on ho (singleton_subset_iff.mp hv) hc.symm
  exact ⟨f,mem_filter.mpr ⟨hf,he.symm ▸ hZ⟩,he⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot

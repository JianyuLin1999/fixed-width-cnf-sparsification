import PivotSmall

/-!
# Inverting the free-vertex injection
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


theorem inverse_on (hw : W.card = m) (hi : Set.InjOn f W) :
    ∃ e : Fin m → Fin n, Injective e ∧ (∀ y, e y ∈ W) ∧
      LeftInverse f e ∧ (∀ v ∈ W, e (f v) = v) := by
  have he : W.image f = univ := (card_eq_iff_eq_univ _).mp (by
    rw [card_image_of_injOn hi,hw,Fintype.card_fin])
  have hh (y : Fin m) := mem_image.mp (show y ∈ W.image f by rw [he];simp)
  choose e hu hy using hh
  exact ⟨e,LeftInverse.injective hy,hu,hy,fun v hv => hi (hu (f v)) hv (hy (f v))⟩

theorem lift_universal {R : Host m} (hu : Universal R Δ ρ) (ha : available G d W)
    (hw : W.card = m) (hi : Set.InjOn f W)
    {e : Fin m → Fin n} (he : ∀ v ∈ W, e (f v) = v) :
    Fills G (pushGraph R e) d Δ ρ m := by
  intro J hj hd ho
  obtain ⟨σ,hσ⟩ := hu J hj hd ho
  let g := σ.symm ∘ f
  have hg : Set.InjOn g W := fun _ hx _ hy hh => hi hx hy (σ.symm.injective hh)
  refine ⟨_,mem_admitted ha hw hg J,?_⟩
  intro E hE
  obtain ⟨hp,ht⟩ := mem_filter.mp hE
  have h₁ : (E.image g).map σ.toEmbedding = E.image f := by
    rw [map_eq_image,image_image]
    have hg' : σ.toEmbedding ∘ g = f := by funext v; simp [g]
    rw [hg']
  have h₂ : E.image f ∈ R := hσ (mem_image.mpr ⟨_,ht,h₁⟩)
  refine mem_image.mpr ⟨_,h₂,?_⟩
  rw [image_image]
  exact (image_congr (g:=id) (fun _ hv => he _ ((mem_powersetCard.mp hp).1 hv))).trans
    image_id

end
end Flagship.Containers.Routing.Universality.Pivot

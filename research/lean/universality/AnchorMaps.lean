import RootAnchor

/-!
# Compatible inverse images of a forbidden graph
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

def continues (W : Finset (Fin n)) (e f : Fin n → Fin n) :=
  Injective f ∧ ∀ x ∈ W, f x = e x

theorem continues.along (h : continues W e e') : W.image e' = W.image e :=
  image_congr fun x hx => h.2 x hx

theorem continues.range (h : continues W e e') {x : Fin n} :
    e' x ∈ W.image e ↔ x ∈ W := by
  rw [←h.along]
  refine ⟨?_,fun hx => mem_image_of_mem _ hx⟩
  intro hx
  obtain ⟨y,hy,he⟩ := mem_image.mp hx
  exact h.1 he ▸ hy

def permits (W : Finset (Fin n)) (e : Fin n → Fin n) (C H : Host n) :=
  univ.filter fun f => continues W e f ∧ respects C H f

theorem permits.sub (hr : R ⊆ permits W e C H) (hf : F ⊆ C) : R ⊆ permits W e F H := by
  intro f h
  obtain ⟨ha,hb⟩ := (mem_filter.mp (hr h)).2
  exact mem_filter.mpr ⟨mem_univ _,ha,hb.mono hf⟩

theorem Anchors.external (ha : Anchors H G X W e ω p) (hg : Disjoint C G)
    (hf : e' ∈ permits W e C H) : externalTo C W := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hf).2
  intro E he hs
  have he' : E.image e' = E.image e := image_congr fun x hx => h₁.2 x (hs hx)
  exact disjoint_left.mp hg he (ha.inside _ hs (he' ▸ h₂ E he))

theorem Anchors.exclude (ha : Anchors H G X W e ω p) (hg : Disjoint C G)
    (hf : e' ∈ permits W e C H) : Disjoint (vertices C) X := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hf).2
  refine disjoint_left.mpr fun v hv hx => ?_
  obtain ⟨E,he,hy⟩ := mem_biUnion.mp hv
  refine ha.external hg hf E he fun u hu => h₁.range.mp (ha.inward v hx ?_)
  rw [←h₁.2 _ (ha.cover hx)]
  exact mem_step.mpr (.inr ⟨E.image e',h₂ _ he,mem_image_of_mem _ hy,mem_image_of_mem _ hu⟩)

theorem Anchors.density (ha : Anchors H G X W e ω p) (hg : Disjoint C G)
    (hf : e' ∈ permits W e C H) :
    (ω^7)^C.card ≤ shapeMass (vertices C \ W) C p := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hf).2
  have hi := h₁.1
  have hh : pushGraph C e' ⊆ H := image_subset_iff.mpr h₂
  have hx : externalTo (pushGraph C e') (W.image e) := by
    intro A hA hs
    obtain ⟨E,he,rfl⟩ := mem_image.mp hA
    exact ha.external hg hf E he (fun _ hv => h₁.range.mp (hs (mem_image_of_mem _ hv)))
  have h := ha.closed _ hh hx
  rw [shapeMass, push_card (hi.injOn) (subset_univ _), push_vertices,←h₁.along,
    ←image_sdiff _ _ hi, card_image_of_injective _ hi] at h
  exact h

theorem Anchors.free (ha : Anchors H G X W e ω p) (h₀ : C.Nonempty) (hg : Disjoint C G)
    (hf : e' ∈ permits W e C H) : (vertices C \ W).Nonempty := by
  obtain ⟨E,he⟩ := h₀
  exact sdiff_nonempty.mpr fun h => ha.external hg hf E he ((supported he).trans h)

end
end Flagship.Containers.Routing.Universality.Pivot

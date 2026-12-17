import PinParts
import PivotPull
import AnchorMaps

/-!
# Closed patches with different host and target orders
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

def guarded (J : Host m) (A₀ : Finset (Fin m)) (a : ℝ) :=
  ∀ F ⊆ J, externalTo F A₀ → a * F.card ≤ (vertices F \ A₀).card

structure Patch (J : Host m) (G₀ : Host n) (X Z : Finset (Fin n)) (e : Fin n → Fin m)
    (a : ℝ) : Prop where
  inj : Set.InjOn e Z
  inside : ∀ E ⊆ Z, E.image e ∈ J → E ∈ G₀
  cover : X ⊆ Z
  inward : ∀ v ∈ X, stepSet J (e v) ⊆ Z.image e
  closed : guarded J (Z.image e) a

structure Match (C : Host n) (J : Host m) (Z : Finset (Fin n)) (e f : Fin n → Fin m) : Prop where
  inj : Set.InjOn f ↑(vertices C ∪ Z)
  ext : ∀ x ∈ Z, f x = e x
  edges : respects C J f

theorem Match.range (h : Match C J Z e f) {x : Fin n} (hx : x ∈ vertices C) :
    f x ∈ Z.image e ↔ x ∈ Z := by
  rw [←image_congr h.ext]
  refine ⟨?_,fun h' => mem_image_of_mem _ h'⟩
  intro h'
  obtain ⟨y,hy,he⟩ := mem_image.mp h'
  exact h.inj (mem_union_right _ hy) (mem_union_left _ hx) he ▸ hy

theorem Match.sub (h : Match C J Z e f) (hb : B ⊆ C) :
    Match B J Z e f := by
  refine ⟨h.inj.mono ?_,h.ext,h.edges.mono hb⟩
  intro v hv
  rcases mem_union.mp hv with hh|hh
  · obtain ⟨E,he,hu⟩ := mem_biUnion.mp hh
    exact mem_union_left _ (supported (hb he) hu)
  exact mem_union_right _ hh

theorem Patch.out (ha : Patch J G₀ X Z e a) (hg : Disjoint C G₀)
    (h : Match C J Z e f) : externalTo C Z := by
  intro E he hs
  have he' : E.image f = E.image e := image_congr fun x hx => h.ext x (hs hx)
  exact disjoint_left.mp hg he (ha.inside _ hs (he' ▸ h.edges E he))

theorem Patch.exclude (ha : Patch J G₀ X Z e a) (hg : Disjoint C G₀)
    (h : Match C J Z e f) : Disjoint (vertices C) X := by
  refine disjoint_left.mpr fun v hv hx => ?_
  obtain ⟨E,he,hy⟩ := mem_biUnion.mp hv
  refine ha.out hg h E he fun u hu => (h.range (supported he hu)).mp (ha.inward v hx ?_)
  rw [←h.ext _ (ha.cover hx)]
  exact mem_step.mpr (.inr ⟨E.image f,h.edges _ he,mem_image_of_mem _ hy,mem_image_of_mem _ hu⟩)

theorem Patch.transfer (ha : Patch J G₀ X Z e a) (hg : Disjoint C G₀)
    (h : Match C J Z e f) :
    a * C.card ≤ (vertices C \ Z).card := by
  have hh : pushGraph C f ⊆ J := image_subset_iff.mpr h.edges
  have hx : externalTo (pushGraph C f) (Z.image e) := by
    intro A hA hs
    obtain ⟨E,he,rfl⟩ := mem_image.mp hA
    exact ha.out hg h E he fun _ hv => (h.range (supported he hv)).mp (hs (mem_image_of_mem _ hv))
  have ht := ha.closed _ hh hx
  rw [push_card h.inj subset_union_left,push_vertices,←image_congr h.ext] at ht
  refine ht.trans (Nat.cast_le.mpr (le_trans (card_le_card ?_) (card_image_le (f:=f))))
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun hu => hn (mem_image_of_mem _ hu)⟩)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot

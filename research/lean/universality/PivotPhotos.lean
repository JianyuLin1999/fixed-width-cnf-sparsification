import PivotForest

/-!
# Local charges at an image point by rooting one component
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {R : Finset (Fin n → Fin m)} {z₀ t₀ : Fin m}


def mapsInto (C : Host n) (J : Host m) :=
  (univ : Finset (Fin n → Fin m)).filter (respects C J)

def photos (z : Fin m) (C : Host n) (J : Host m) :=
  traces z (vertices C) (mapsInto C J)

theorem Parts.photos_le (hp : Parts C k) (z : Fin m) (hc : C ⊆ pairs n)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) :
    (photos z C J).card ≤ countCap m Δ k (vertices C).card :=
  (hp.count z hc hj hd (fun f hf => (mem_filter.mp (show f ∈ mapsInto C J from hf)).2)).1

theorem Parts.image_le (hp : Parts C k) (z a : Fin m) (hc : C ⊆ pairs n)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) :
    m * ((photos z C J).filter (fun f => a ∈ (vertices C).image f)).card ≤
      (vertices C).card * countCap m Δ k (vertices C).card := by
  let L := fun x : Fin n => (mapsInto C J).filter (fun f => f x = a)
  let F := fun x => traces z (vertices C) (L x)
  have hs : (photos z C J).filter (fun f => a ∈ (vertices C).image f) ⊆
      (vertices C).biUnion F := by
    intro g hg
    obtain ⟨hg,ha⟩ := mem_filter.mp hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    obtain ⟨x,hx,he⟩ := mem_image.mp ha
    rw [cut_at hx] at he
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,he⟩,rfl⟩⟩
  refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Finset.mul_sum]
  have h (x) (hx : x ∈ vertices C) : m * (F x).card ≤ countCap m Δ k (vertices C).card := by
    have hr : ∀ f ∈ L x, respects C J f :=
      fun _ hf => (mem_filter.mp (mem_filter.mp hf).1).2
    exact (hp.count z hc hj hd hr).2 x hx a (fun _ hf => (mem_filter.mp hf).2)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

end
end Flagship.Containers.Routing.Universality.Pivot

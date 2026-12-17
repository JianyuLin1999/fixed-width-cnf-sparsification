import PinFree

/-!
# A short path away from the prescribed vertices stays in the free graph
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

theorem Frame.expand (h : Frame Z e ν ι) (he : Set.InjOn e Z) (hm : Z.card + r = m)
    {y : Fin m} (hy : y ∉ Z.image e) : ι (ν y) = y := by
  have hh : (univ.image ι) = univ \ Z.image e := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _,h.free _⟩
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn he,
      card_image_of_injective _ h.cancel.injective,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨u,_,rfl⟩ := mem_image.mp (show y ∈ univ.image ι by
    rw [hh]; exact mem_sdiff.mpr ⟨mem_univ _,hy⟩)
  rw [h.cancel]

theorem one_step {x y : Fin m} (hj : J ⊆ pairs m)
    (hx : ι (ν x) = x) (hy : ι (ν y) = y) (h : y ∈ stepSet J x) :
    ν y ∈ stepSet (pull univ J ι) (ν x) := by
  rcases mem_step.mp h with rfl | ⟨E,hE,hx',hy'⟩
  · exact mem_step.mpr (.inl rfl)
  by_cases hxy : x = y
  · exact mem_step.mpr (.inl (congrArg ν hxy.symm))
  have h' : ({x,y} : Finset (Fin m)) = E := by
    apply eq_of_subset_of_card_le (insert_subset hx' (singleton_subset_iff.mpr hy'))
    rw [card_pair hxy,(mem_powersetCard.mp (hj hE)).2]
  have hν : ν x ≠ ν y := fun h => hxy (hx.symm.trans ((congrArg ι h).trans hy))
  refine mem_step.mpr (.inr ⟨{ν x,ν y},mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,card_pair hν⟩,?_⟩,by simp,by simp⟩)
  rwa [image_insert,image_singleton,hx,hy,h']

theorem path {x y : Fin m} (hj : J ⊆ pairs m)
    (hx : ∀ z ∈ reach J x i, ι (ν z) = z) (hy : y ∈ reach J x i) :
    ν y ∈ reach (pull univ J ι) (ν x) i := by
  induction i generalizing y with
  | zero =>
    simp only [reach,mem_singleton] at *
    rw [hy]
  | succ i ih =>
    have h : ∀ z ∈ reach J x i, ι (ν z) = z := fun z hz => hx z (step_up _ _ _ hz)
    have hb := hx _ hy
    rw [reach] at hy ⊢
    obtain ⟨z,hz,hs⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨_,ih h hz,one_step hj (h _ hz) hb hs⟩

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot

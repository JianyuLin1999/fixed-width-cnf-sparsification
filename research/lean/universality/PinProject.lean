import PinPath

/-!
# Transfer of separation and of the unrooted constraints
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

theorem Frame.separate (h : Frame Z e ν ι) (he : Set.InjOn e Z) (hm : Z.card + r = m)
    (hj : J ⊆ pairs m) (hz : Disjoint T Z)
    (hs : separated (pull univ J ι) (T.image π) D)
    (hf : far J (T.image (complete Z e ι π)) (Z.image e) D) :
    separated J (T.image (complete Z e ι π)) D := by
  intro x hx y hy hr
  have ha : ∀ z ∈ reach J x (D+D), ι (ν z) = z :=
    fun z hz => h.expand he hm (fun he' => hf x hx z he' hz)
  have h' := path hj ha hr
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [use_free hz hv,use_free hz hw,h.cancel,h.cancel] at h'
  rw [use_free hz hv,use_free hz hw,hs _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hw) h']

theorem project_respects (hi : Set.InjOn π W) (hz : Disjoint W Z)
    (hh : C ⊆ pairs n) (hw : vertices C ⊆ W)
    (he : respects C J (complete Z e ι π)) :
    respects C (pull univ J ι) π := by
  intro E hE
  have hs : E ⊆ W := (supported hE).trans hw
  have hc : (E.image π).card = 2 := by
    rw [card_image_of_injOn (hi.mono (show (E : Set (Fin n)) ⊆ W from hs)),
      (mem_powersetCard.mp (hh hE)).2]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,?_⟩
  rw [image_image,show E.image (ι ∘ π) = E.image (complete Z e ι π) from
    image_congr (fun _ hv => (use_free hz (hs hv) _ _ _).symm)]
  exact he E hE

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot

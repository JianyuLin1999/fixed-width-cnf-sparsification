import PinModel

/-!
# From a legal template placement to a closed patch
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

variable {τ : Fin n → Fin n}

theorem relabel_on (hi : Set.InjOn e W) (ht : Set.InjOn τ W) (o₀ : Fin n) :
    ∃ f : Fin n → Fin m, Set.InjOn f (W.image τ) ∧
      (∀ v ∈ W, f (τ v) = e v) ∧ (W.image τ).image f = W.image e := by
  have : Nonempty (Fin n) := ⟨o₀⟩
  let f := e ∘ invFunOn τ (W : Set (Fin n))
  have hf : ∀ v ∈ W, f (τ v) = e v :=
    fun _ hv => congrArg e (ht.leftInvOn_invFunOn hv)
  refine ⟨f,?_,hf,?_⟩
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [hf u hu,hf v hv] at he
    exact congrArg τ (hi hu hv he)
  rw [image_image]
  exact image_congr (fun _ hv => hf _ hv)

theorem Model.move (h : Model J W e o₀ K L a ρ) (hj : J ⊆ pairs m)
    (ht : Set.InjOn τ W) (hg : pushGraph (pull W J e) τ ⊆ G₀)
    (hb : Disjoint ((fringe W (pull W J e) o₀ L).image τ) Y) :
    ∃ X f, Patch J G₀ X (W.image τ) f a ∧ Disjoint (W.image τ \ X) Y := by
  obtain ⟨f,hi,hf,he⟩ := relabel_on h.inject ht o₀
  let T := (fringe W (pull W J e) o₀ L).image τ
  refine ⟨W.image τ \ T,f,⟨hi,?_,sdiff_subset,?_,by rw [he];exact h.closed⟩,?_⟩
  · intro E hE hx
    obtain ⟨A,ha,rfl⟩ := subset_image_iff.mp hE
    rw [image_image,show A.image (f ∘ τ) = A.image e from
      image_congr (fun _ hu => hf _ (ha hu))] at hx
    have hc := (mem_powersetCard.mp (hj hx)).2
    rw [card_image_of_injOn (h.inject.mono (show (A : Set (Fin n)) ⊆ W from ha))] at hc
    exact hg (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ha,hc⟩,hx⟩,rfl⟩)
  · intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [hf _ hu,he]
    exact h.inward (Classical.byContradiction fun hh => hn (mem_image_of_mem _ (mem_sdiff.mpr ⟨hu,hh⟩)))
  refine hb.mono_left fun v hv => ?_
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  exact of_not_not (fun h' => hn (mem_sdiff.mpr ⟨hv,h'⟩))

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot

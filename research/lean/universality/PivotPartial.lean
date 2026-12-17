import PivotPush

/-!
# A free embedding on the uncovered vertices
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def EmbedsOn (F A : Host n) (U W : Finset (Fin n)) (g : Fin n → Fin n) : Prop :=
  Set.InjOn g U ∧ (∀ v ∈ U, g v ∈ W) ∧ respects F A g

theorem partial_copy (hF : F ⊆ pairs n) (hv : vertices F ⊆ U)
    (hf : Set.InjOn f U) (hw : W.card = m) (hg : Set.InjOn g W)
    (h : pull W (pushGraph F f) g ⊆ A) :
    ∃ l, EmbedsOn F A U W l := by
  obtain ⟨e,he,he',hel,_⟩ := inverse_on hw hg
  let l := e ∘ f
  have hi : Set.InjOn l U := fun _ hx _ hy hz => hf hx hy (he hz)
  refine ⟨l,hi,fun _ _ => he' _,?_⟩
  intro E hE
  have hs := (supported hE).trans hv
  apply h
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_iff.mpr
    (fun _ _ => he' _),?_⟩,?_⟩
  · rw [card_image_of_injOn (hi.mono (show (E : Set (Fin n)) ⊆ U from hs)),
      (mem_powersetCard.mp (hF hE)).2]
  rw [image_image, show g ∘ l = f by funext x; exact hel _]
  exact mem_image_of_mem _ hE

theorem place_residue (hm : 0 < m) (hu : U.card = m) (h : Fills G A d Δ ρ m)
    (hF : F ⊆ pairs n) (hd : Deg F Δ) (ho : One F ρ) (hv : vertices F ⊆ U) :
    ∃ W, available G d W ∧ W.card = m ∧ ∃ l, EmbedsOn F A U W l := by
  obtain ⟨f,hf⟩ := space_exists hu hm
  have hi : Set.InjOn f U := (mem_filter.mp hf).2
  obtain ⟨R,hR,hs⟩ := h _ (push_simple hi hv hF) (push_deg hu hi hv hd) (push_one hi hv ho)
  obtain ⟨W,hw,hc,g,hg,rfl⟩ := (mem_filter.mp hR).2
  exact ⟨W,hw,hc,partial_copy hF hv hi hc hg hs⟩

end
end Flagship.Containers.Routing.Universality.Pivot

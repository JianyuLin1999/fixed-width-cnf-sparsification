import PivotPartial

/-!
# Matching the blocks of two equal-sized packings
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {M N R : Host n}


theorem row_transport (hm : Rows M d) (hn : Rows N d) (hk : M.card = N.card) :
    ∃ l, EmbedsOn (packed M) (packed N) (vertices M) (vertices N) l := by
  let π : M ≃ N := equivOfCardEq hk
  let σ : ∀ S : M, (S : Finset (Fin n)) ≃ ((π S) : Finset (Fin n)) :=
    fun S => equivOfCardEq ((hm.1 _ S.property).trans (hn.1 _ (π S).property).symm)
  have hu (v : Fin n) (hv : v ∈ vertices M) : ∃ S : M, v ∈ (S : Finset (Fin n)) := by
    obtain ⟨E,he,hx⟩ := mem_biUnion.mp hv
    exact ⟨⟨E,he⟩,hx⟩
  let l := fun v : Fin n => if hv : v ∈ vertices M then
    ((σ (hu v hv).choose) ⟨v,(hu v hv).choose_spec⟩).val else v
  have h₁ (S : M) (v : Fin n) (hv : v ∈ S.val) :
      l v = (σ S ⟨v,hv⟩).val := by
    have hx := supported S.property hv
    have hy : (hu v hx).choose = S := Subtype.ext (hm.2 _ (hu v hx).choose.property
      _ S.property v (hu v hx).choose_spec hv)
    unfold l
    rw [dif_pos hx]
    subst S
    rfl
  have h₂ (S : M) (v : Fin n) (hv : v ∈ S.val) : l v ∈ (π S).val := by
    rw [h₁ S v hv]
    exact (σ S ⟨v,hv⟩).property
  have hi : Set.InjOn l (vertices M) := by
    intro v hv w hw he
    obtain ⟨S,hs⟩ := hu v hv
    obtain ⟨T,ht⟩ := hu w hw
    have hh : S = T := π.injective (Subtype.ext (hn.2 _ (π S).property _ (π T).property (l v)
      (h₂ S _ hs) (by rw [he];exact h₂ T _ ht)))
    subst T
    rw [h₁ S v hs,h₁ S w ht] at he
    exact congrArg Subtype.val ((σ S).injective (Subtype.ext he))
  refine ⟨l,hi,?_,?_⟩
  · intro v hv
    obtain ⟨S,hs⟩ := hu v hv
    exact supported (π S).property (h₂ S v hs)
  intro E he
  obtain ⟨S,hS,hh⟩ := mem_biUnion.mp he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
  refine mem_biUnion.mpr ⟨_,(π ⟨S,hS⟩).property,
    mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun v hv => h₂ _ v (hs hv)),?_⟩⟩
  rw [card_image_of_injOn (hi.mono (show (E : Set (Fin n)) ⊆ vertices M from
    hs.trans (supported hS))),hc]

end
end Flagship.Containers.Routing.Universality.Pivot

import PivotTrace

/-!
# Adding one adjacent point to a prescription
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {R : Finset (Fin n → Fin m)} {z₀ t₀ : Fin m}


theorem add_step (z : Fin m) (hj : J ⊆ pairs m) (hd : Deg J Δ)
    (hr : ∀ f ∈ R, respects C J f) (hv : v ∈ T) (hy : w' ∈ stepSet C v) :
    (traces z (insert w' T) R).card ≤ (traces z T R).card * (2*Δ+1) := by
  let H := fun r : Fin n → Fin m =>
    (stepSet J (r v)).image (fun a => Function.update r w' a)
  have hs : traces z (insert w' T) R ⊆ (traces z T R).biUnion H := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem (cutMap z T) hf,?_⟩
    refine mem_image.mpr ⟨f w',?_,?_⟩
    · rw [cut_at hv]
      exact (hr f hf).step hy
    funext x
    by_cases hx : x = w'
    · subst x
      simp
    simp [hx,cutMap]
  exact (card_le_card hs).trans (card_biUnion_le_card_mul _ H _ fun _ _ =>
    card_image_le.trans (step_size hj hd _))

theorem Whole.grow {T : Finset (Fin n)} (ha : Whole C) (z : Fin m) (hj : J ⊆ pairs m) (hd : Deg J Δ)
    (hr : ∀ f ∈ R, respects C J f) (hs : T ⊆ vertices C) (ht : T.Nonempty) :
    (traces z (vertices C) R).card ≤
      (traces z T R).card * (2*Δ+1)^((vertices C).card - T.card) := by
  by_cases he : T = vertices C
  · simp [he]
  obtain ⟨E,hE,⟨u,hu,h⟩,v,hv,hv'⟩ := ha.2 T hs ht he
  have hs' : insert v T ⊆ vertices C := insert_subset (supported hE hv) hs
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
  refine (Whole.grow ha z hj hd hr hs' (insert_nonempty ..)).trans ?_
  have hg := add_step z hj hd hr h (show v ∈ stepSet C u from
    mem_step.mpr (.inr ⟨E,hE,hu,hv⟩))
  refine (Nat.mul_le_mul_right _ hg).trans ?_
  rw [card_insert_of_notMem hv',mul_assoc,←pow_succ',
    show (vertices C).card - (T.card+1) + 1 = (vertices C).card - T.card by omega]
termination_by (vertices C).card - T.card
decreasing_by rw [card_insert_of_notMem hv'];omega

end
end Flagship.Containers.Routing.Universality.Pivot

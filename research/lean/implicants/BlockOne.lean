import BlockHitting

/-!
# A single row determines the optimal coefficients
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

theorem one_term (E : Finset V) :
    terms ({E} : Graph V) E = E.image (fun v => ({v} : Finset V)) := by
  ext R
  constructor
  · intro hr
    have h := (terms_ready _ _ _ hr).2
    obtain ⟨v,hv,hr'⟩ := not_disjoint_iff.mp (h.1 E (mem_singleton_self _))
    have ht : meets ({E} : Graph V) {v} := by
      intro F hf
      rw [mem_singleton.mp hf]
      exact not_disjoint_iff.mpr ⟨v,hv,mem_singleton_self _⟩
    exact mem_image.mpr ⟨v,hv,h.2 _ (singleton_subset_iff.mpr hr') ht⟩
  intro hr
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
  refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hv),?_,?_⟩
  · intro F hf
    rw [mem_singleton.mp hf]
    exact not_disjoint_iff.mpr ⟨v,hv,mem_singleton_self _⟩
  intro S hs ht
  obtain ⟨u,_,hu⟩ := not_disjoint_iff.mp (ht E (mem_singleton_self _))
  have he := mem_singleton.mp (hs hu)
  exact Subset.antisymm hs (singleton_subset_iff.mpr (he ▸ hu))

theorem one_price (E : Finset V) (q : V → ℝ) :
    termWeight {E} E q = ∑ v ∈ E, q v := by
  rw [termWeight,one_term,sum_image]
  · simp [product]
  exact fun x _ y _ h => singleton_injective h

theorem one_chance (E : Finset V) (p : V → ℝ) :
    chance {E} E p = 1 - rests p E := by
  have h : ∀ X : Finset V, (if meets {E} X then (1:ℝ) else 0) +
      (if Disjoint X E then 1 else 0) = 1 := by
    intro X
    by_cases hx : Disjoint E X
    · simp [meets,hx,hx.symm]
    have hh : ¬Disjoint X E := fun h => hx h.symm
    simp [meets,hx,hh]
  rw [eq_sub_iff_add_eq,chance,rests,←Rounding.absent (Subset.refl E),←Rounding.both]
  simp only [h,mean_const]

theorem local_iff (hp : Valid p) (hq : ∀ v, 0 ≤ q v) (H : Graph V) :
    feasible H p q ↔ ∀ G : Graph V, (∀ F ∈ G, ∃ E ∈ H, F ⊆ E) →
      ∀ W, termWeight G W q ≤ chance G W p := by
  constructor
  · intro hh G hg W
    apply chance_lb hp hq _ W
    intro F hf S hs
    obtain ⟨E,he,h⟩ := hg F hf
    exact hh E he S (hs.trans h)
  intro h E he S hs
  rw [←one_price,←one_chance]
  exact h {S} (fun F hf => ⟨E,he,(mem_singleton.mp hf).subset.trans hs⟩) S

end
end Flagship.Containers.Routing.Transversal

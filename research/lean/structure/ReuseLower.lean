import ReuseRows

/-!
# A trace visible on one variable in each block
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}


def PairsOnly (N : Graph R) :=
  ∀ E ∈ N, ∃ x y, x ≠ y ∧ E = {x,y}

theorem PairsOnly.sizes (h : PairsOnly N) (E : Finset R) (he : E ∈ N) : E.card = 2 := by
  obtain ⟨x,y,hx,rfl⟩ := h E he
  exact card_pair hx

theorem two (x y : R) : ({x,y} : Finset R).card ≤ 2 := by
  by_cases h : x = y
  · simp [h]
  exact (card_pair h).le

variable [Fintype R]

theorem seen (h : PairsOnly N) (i : Fin k) (j : Fin m) :
    Trace (family N k m) univ (fixed R i j) (ground R i j) (fun x => x.1.1) N := by
  have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
  refine ⟨?_,subset_univ _,subset_univ _,?_,?_⟩
  · by_contra hn
    obtain ⟨E,he,hh⟩ := (lit hm).mp hn
    obtain ⟨x,y,_,rfl⟩ := h E he
    exact (at_fixed i j x i).mp (one_on.mp (hh x (by simp)) i) rfl
  · intro u hu v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    change _ ↔ ({x,y} : Finset R) ∈ N
    rw [lit hm]
    constructor
    · rintro ⟨E,he,hh⟩
      have hs : E ⊆ {x,y} := fun z hz => (at_pair i j _ _ z).mp (hh z hz)
      have heq := eq_of_subset_of_card_le hs ((two x y).trans (h.sizes E he).ge)
      exact heq ▸ he
    exact fun hh => ⟨_,hh,fun z hz => (at_pair i j _ _ z).mpr hz⟩
  · intro E he
    obtain ⟨x,y,_,rfl⟩ := h E he
    exact ⟨selected i j x,mem_image_of_mem _ (mem_univ _),
      selected i j y,mem_image_of_mem _ (mem_univ _),rfl⟩

theorem strictly (h : PairsOnly N) (hn : Thin N) (he : N.Nonempty)
    (hk : 0 < k) (hm : 0 < m) (hf : Model (family N k m) univ d r) :
    N.card < Fintype.card R*d := by
  have hw := occurrence (seen h ⟨0,hk⟩ ⟨0,hm⟩) hn he hf
  rwa [number_free] at hw

end
end Flagship.Containers.Routing.Reused.Hierarchy

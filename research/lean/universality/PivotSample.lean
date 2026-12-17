import PivotTiles

/-!
# A switching bound for sampling without replacement
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def layer (n s : ℕ) := powersetCard s (univ : Finset (Fin n))

def above (s : ℕ) (T : Finset (Fin n)) :=
  (layer n s).filter (fun U => T ⊆ U)

theorem above_iff : U ∈ above s T ↔ U.card = s ∧ T ⊆ U := by
  simp [above,layer,mem_powersetCard]

theorem sample_step (s : ℕ) (hv : v ∉ T) :
    (above s (insert v T)).card * n ≤ (above s T).card * s := by
  let Q := fun U : Finset (Fin n) => U
  let A := (above s T).sigma (α:=fun _ => Fin n) Q
  let B := above s (insert v T) ×ˢ (univ : Finset (Fin n))
  have ha : A.card = (above s T).card * s :=
    (card_sigma ..).trans (sum_const_nat fun _ hu => (above_iff.mp hu).1)
  have hb : B.card = (above s (insert v T)).card*n := by simp [B]
  rw [←ha,←hb]
  let g := fun i : Finset (Fin n) × Fin n =>
    Sigma.mk (β:=fun _ : Finset (Fin n) => Fin n)
      (i.1.map (Equiv.swap v i.2).toEmbedding) i.2
  apply card_le_card_of_injOn g
  · rintro ⟨U,x⟩ hi
    obtain ⟨hc,h⟩ := above_iff.mp (mem_product.mp hi).1
    have hu := h (mem_insert_self ..)
    refine mem_sigma.mpr ⟨above_iff.mpr ⟨by simp [g,hc],?_⟩,?_⟩
    · intro y hy
      rw [mem_map_equiv]
      by_cases he : y = x
      · simpa [he] using hu
      have hn : y ≠ v := fun h' => hv (h' ▸ hy)
      rw [Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne hn he]
      exact h (mem_insert_of_mem hy)
    change x ∈ U.map (Equiv.swap v x).toEmbedding
    simpa [mem_map_equiv] using hu
  rintro ⟨U,x⟩ _ ⟨W,y⟩ _ he
  have h : x = y := eq_of_heq (Sigma.mk.inj he).2
  subst y
  have hu := Finset.map_injective (Equiv.swap v x).toEmbedding (Sigma.mk.inj he).1
  exact Prod.ext hu rfl

end
end Flagship.Containers.Routing.Universality.Pivot

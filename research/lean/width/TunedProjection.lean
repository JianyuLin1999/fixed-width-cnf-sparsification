import TunedMass
import Existential

/-!
# Heterogeneous witness counts and simultaneous partial coverage
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Existential
variable {M : ℕ} {δ D ε : ℝ} {P : ℕ → ℝ}


def projections (b : Fin M → ℕ) (G : ∀ i, Piece n (b i)) : Set (Assignment n) :=
  {x | ∃ i, x ∈ Projected.Proj (G i)}

def copiesPaid (b : Fin M → ℕ) := ∑ i, 2^(b i)

theorem witness_count (b : Fin M → ℕ) :
    Fintype.card (Σ i, Assignment (b i)) = copiesPaid b := by
  rw [Fintype.card_sigma]
  simp [copiesPaid,Assignment]

def numbering (b : Fin M → ℕ) :
    Fin (copiesPaid b) ≃ (Σ i, Assignment (b i)) :=
  (Fintype.equivFinOfCardEq (witness_count b)).symm

def expand (b : Fin M → ℕ) (G : ∀ i, Piece n (b i)) (j : Fin (copiesPaid b)) : CNF n :=
  slice (G (numbering b j).1) (numbering b j).2

theorem expansion (b : Fin M → ℕ) (G : ∀ i, Piece n (b i)) :
    covered (expand b G) = projections b G := by
  ext x
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨(numbering b j).1,(numbering b j).2,(slice_sol _ _ _).mp hj⟩
  rintro ⟨i,y,hy⟩
  obtain ⟨j,hj⟩ := (numbering b).surjective ⟨i,y⟩
  refine ⟨j,?_⟩
  unfold expand
  rw [hj]
  exact (slice_sol _ _ _).mpr hy

variable {F : CNF (size k d m)} {μ : Law (size k d m)}

theorem projected_heavy (one : OnePiece factor k d m F μ)
    {b : Fin M → ℕ} (G : ∀ i, Piece (size k d m) (b i))
    (hw : ∀ i, Projected.Width (G i) k) (hs : projections b G ⊆ sol F)
    (hm : (copiesPaid b:ℝ) * pieceMass factor k d m < μ.mass (projections b G)) :
    ∃ i, threshold k d m < ((charged k d m (observed (G i))).card:ℝ) := by
  rw [← expansion] at hs hm
  obtain ⟨j,hj⟩ := finite_obstruction one (G:=expand b G)
    (fun j => slice_width (hw (numbering b j).1) _) (fun j x hx => hs ⟨j,hx⟩) hm
  refine ⟨(numbering b j).1,hj.trans_le (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro C hc
  obtain ⟨hc,hc'⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨full_width_observed (hw _) hc hc'.1,hc'⟩

end
end Flagship.Tuned

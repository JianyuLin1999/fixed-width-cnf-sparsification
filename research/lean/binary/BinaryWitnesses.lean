import BinaryProfile
import TunedProjection

/-!
# Partial coverage and heterogeneous Boolean witnesses
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


open Existential

/-- Two kinds of sound unions are tested against the same law. All resources
in the conclusions are measured on original observed input clauses only. -/
structure Challenge (F : CNF n) (μ : Law n) (D R price : ℝ) : Prop where
  positive : positiveInput 2 F
  full : μ.mass (sol F) = 1
  ordinary : ∀ {l : ℕ} (V : Fin l → CNF n), (∀ i, width 2 (V i)) →
    covered V ⊆ sol F → (l:ℝ)*price < μ.mass (covered V) →
    ∃ i, Witness F (V i) D R
  projected : ∀ {l : ℕ} {b : Fin l → ℕ} (V : ∀ i, Piece n (b i)),
    (∀ i, Projected.Width (V i) 2) → Tuned.projections b V ⊆ sol F →
    (Tuned.copiesPaid b:ℝ)*price < μ.mass (Tuned.projections b V) →
    ∃ i, Witness F (observed (V i)) D R

theorem build_challenge {F : CNF n} {μ : Law n}
    (hp : positiveInput 2 F) (hf : μ.mass (sol F) = 1)
    (ha : ∀ {l : ℕ} (V : Fin l → CNF n), (∀ i, width 2 (V i)) →
      covered V ⊆ sol F → (l:ℝ)*p < μ.mass (covered V) → ∃ i, Witness F (V i) D R) :
    Challenge F μ D R p := by
  refine ⟨hp,hf,ha,?_⟩
  intro l b V hw hs hm
  rw [← Tuned.expansion] at hs hm
  obtain ⟨j,hj⟩ := ha (Tuned.expand b V)
    (fun j => slice_width (hw (Tuned.numbering b j).1) _) hs hm
  refine ⟨(Tuned.numbering b j).1,hj.mono ?_⟩
  intro c hc
  obtain ⟨hc,hf'⟩ := mem_inter.mp hc
  exact mem_inter.mpr ⟨full_width_observed (hw _) hc (hp.1 _ hf').1,hf'⟩

theorem Design.challenge (ha : Design Y B δ) (hd : δ < 1)
    (hx : x ≤ 1) (hD : D ≤ (1-x)*(1-δ)*h/2) (hR : R < (1-δ)*h) (m : ℕ) :
    Challenge (input m Y) (law m Y ha.alphabet) D R (Real.exp (-(x*m) * Real.log B)) := by
  refine build_challenge (ha.positive _) (full_law ..) ?_
  intro l V hw hs hm
  obtain ⟨i,hi⟩ := ha.many hw hs hm
  exact ⟨i,certify hi (by have := ha.blocks; omega) hd hx hD hR⟩

end
end Flagship.Binary

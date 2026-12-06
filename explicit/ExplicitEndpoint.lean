import ExplicitWindow
import SignedFinal

/-! Finite deterministic hard instance. The only input-side hypotheses
are numerical inequalities for the prime field and the chosen number of columns. -/
namespace ExplicitCNF
open Finset Phase3.StandardModel Phase9.MainBound ExactWidth.Prefix
open scoped Classical
variable {s p : ℕ} [Fact p.Prime]

theorem deterministic_sample (d : ℕ) (hs : s≤p) (sz : d+2≤s)
    (large : 48*(d+2)*(d+1)^2≤s) (powle : s^(d+2)≤p) :
    Sample (d+2) (alphabet d hs) (rateFraction d s) := by
  classical
  let x := initialCols hs
  have sz' : d+2 ≤ Fintype.card (Fin s) := by simpa using sz
  have sub : alphabet d hs ⊆ Signed.letters (k:=d+2) x :=
    Finset.image_subset_image (Finset.subset_univ _)
  have kept : (Signed.letters (k:=d+2) x).card ≤ 3*(alphabet d hs).card := by
    unfold Signed.letters
    rw [Finset.card_image_of_injective _ (graph_inj x sz'), card_univ, Fintype.card_fun,
      Fintype.card_fin]
    rw [alphabet,card_letters _ _ sz']
    exact coeffs_third
  simpa only [Fintype.card_fin,rateFraction] using
    (Signed.field_signed_sample d x sz' (by simpa using large) (by simpa using powle)
      (alphabet d hs) sub kept)

theorem rate_range {d : ℕ} (sz : d+2≤s) (active : 3*(48*(d+2)*(d+1)+2*(d+2))≤s) :
    0<rateFraction d s ∧ rateFraction d s≤1 := by
  have pos : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  unfold rateFraction
  exact ⟨by positivity, (div_le_one pos).2 (by exact_mod_cast active)⟩

/-- A sound sparse signed output covers only a bounded fraction of the explicit
product of selected polynomial graphs. Soundness is on every Boolean assignment. -/
theorem one_piece (d : ℕ) (hs : s≤p) (sz : d+2≤s)
    (large : 48*(d+2)*(d+1)^2≤s) (powle : s^(d+2)≤p)
    (active : 3*(48*(d+2)*(d+1)+2*(d+2))≤s) {t : ℕ}
    (G : Formula (Fin t × (Fin s × ZMod p)))
    (b : G.card ≤ densityBudget (s*p) (d+2) * (t*(s*p)))
    (w : ∀ c∈G,c.card≤d+2)
    (sound : ∀ z,models G z → models (input t (edgeFamily d hs)) z) :
    (((assignments t (alphabet d hs)).filter (models G)).card:ℝ) ≤
      ((assignments t (alphabet d hs)).card:ℝ)*(rateFraction d s)^((t:ℝ)/(24*(d+2:ℕ))) := by
  obtain ⟨bp,b1⟩ := rate_range sz active
  exact piece_from_sample d hs sz G b w sound bp b1 (deterministic_sample d hs sz large powle)

/-- Exact disjunctive covers must contain many pieces, even with no algorithmic
restriction on the choice of output formulas. -/
theorem cover_bound (d : ℕ) (hs : s≤p) (sz : d+2≤s)
    (large : 48*(d+2)*(d+1)^2≤s) (powle : s^(d+2)≤p)
    (active : 3*(48*(d+2)*(d+1)+2*(d+2))≤s) {t : ℕ} {I : Type*} [Fintype I]
    (Gs : I → Formula (Fin t × (Fin s × ZMod p)))
    (b : ∀ i,(Gs i).card ≤ densityBudget (s*p) (d+2) * (t*(s*p)))
    (w : ∀ i,∀ c∈Gs i,c.card≤d+2)
    (ec : ∀ z,models (input t (edgeFamily d hs)) z ↔ ∃ i,models (Gs i) z) :
    1 ≤ (Fintype.card I:ℝ)*(rateFraction d s)^((t:ℝ)/(24*(d+2:ℕ))) := by
  obtain ⟨bp,b1⟩ := rate_range sz active
  exact cover_from_sample d hs sz Gs b w ec bp b1 (deterministic_sample d hs sz large powle)

#print axioms deterministic_sample
#print axioms one_piece
#print axioms cover_bound
end ExplicitCNF

import ExplicitPrime
namespace ExplicitCNF
open Finset Phase3.StandardModel Phase3.BlockOptions Phase9.LocalBarrier Phase9.MainBound ExactWidth.Prefix
open scoped Classical
variable {s p : ℕ} [Fact p.Prime]

def densityBudget (h k : ℕ) := h.choose k / (4*h)

theorem budget_four {g h k t : ℕ} (b : g ≤ densityBudget h k * (t*h)) :
    4*g ≤ t*h.choose k := calc
  _ ≤ 4*(densityBudget h k * (t*h)) := Nat.mul_le_mul_left 4 b
  _ = t*(densityBudget h k * (4*h)) := by ring
  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

noncomputable abbrev edgeFamily (d : ℕ) (hs : s≤p) := holes (initialCols hs) (coeffs p (d+1))
noncomputable abbrev alphabet (d : ℕ) (hs : s≤p) := letters (initialCols hs) (coeffs p (d+1))
noncomputable abbrev rateFraction (d s : ℕ) : ℝ := 3*(48*((d:ℝ)+2)*(d+1)+2*(d+2))/s

theorem alpha_non (d : ℕ) (hs : s≤p) : (alphabet d hs).Nonempty := coeffs_non.image _

theorem edge_safe (d : ℕ) (hs : s≤p) :
    ∀ z ∈ alphabet d hs, ∀ e ∈ edgeFamily d hs, ¬ e ⊆ z := holes_safe _ _ 

theorem edge_dense (d : ℕ) (hs : s≤p) :
    (level (V:=Fin s × ZMod p) (d+2)).card ≤ 2*(edgeFamily d hs).card :=
  holes_dense _ _ coeffs_half

theorem edge_inputs (d : ℕ) (hs : s≤p) (sz : d+2 ≤ s) :
    ∀ v, ∃ e ∈ edgeFamily d hs, v∈e := by
  have hp := (Fact.out : p.Prime).pos
  apply holes_occur _ _ (by omega)
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  exact sz.trans (Nat.le_mul_of_pos_right _ hp)

theorem raw_count (d : ℕ) :
    (level (V:=Fin s × ZMod p) (d+2)).card = (s*p).choose (d+2) := by simp [level]

theorem raw_pos (d : ℕ) (sz : d+2 ≤ s) : 0 < (level (V:=Fin s × ZMod p) (d+2)).card := by
  rw [raw_count]; exact Nat.choose_pos (sz.trans (Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos))

/-- For any signed CNF over the original product coordinates. The last premise
is the generic finite sample interface and will be discharged for this alphabet. -/
theorem piece_from_sample (d : ℕ) (hs : s≤p) (sz : d+2≤s) {t : ℕ}
    (G : Formula (Fin t × (Fin s × ZMod p)))
    (b : G.card ≤ densityBudget (s*p) (d+2) * (t*(s*p)))
    (w : ∀ c∈G,c.card≤d+2) (sound : ∀ z,models G z → models (input t (edgeFamily d hs)) z)
    {β : ℝ} (bp : 0<β) (b1 : β≤1) (sam : Sample (d+2) (alphabet d hs) β) :
    (((assignments t (alphabet d hs)).filter (models G)).card:ℝ) ≤
      ((assignments t (alphabet d hs)).card:ℝ)*β^((t:ℝ)/(24*(d+2:ℕ))) := by
  apply full_models_bound (d+2) (by omega) _ _ G
    (holes_width _ _) (alpha_non d hs) (raw_pos d sz) (edge_dense d hs) _ w sound β bp b1 sam
  simpa only [raw_count] using budget_four b

theorem cover_from_sample (d : ℕ) (hs : s≤p) (sz : d+2≤s) {t : ℕ} {I : Type*} [Fintype I]
    (Gs : I → Formula (Fin t × (Fin s × ZMod p)))
    (b : ∀ i,(Gs i).card ≤ densityBudget (s*p) (d+2) * (t*(s*p)))
    (w : ∀ i,∀ c∈Gs i,c.card≤d+2)
    (exactCover : ∀ z,models (input t (edgeFamily d hs)) z ↔ ∃ i,models (Gs i) z)
    {β : ℝ} (bp : 0<β) (b1 : β≤1) (sam : Sample (d+2) (alphabet d hs) β) :
    1 ≤ (Fintype.card I:ℝ)*β^((t:ℝ)/(24*(d+2:ℕ))) := by
  apply cover_size (d+2) (by omega) _ _ Gs
    (holes_width _ _) (alpha_non d hs) (raw_pos d sz) (edge_dense d hs) (edge_safe d hs)
    _ w exactCover β bp b1 sam
  intro i
  simpa only [raw_count] using budget_four (b i)
end ExplicitCNF

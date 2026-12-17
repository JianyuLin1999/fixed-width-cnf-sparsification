import ErrorRates

/-!
# A finite near-unit lower bound for signed, unbounded-width pieces
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube


open Flagship.Projected Typical
variable {β δ : ℝ} {t : ℕ}

abbrev Board (k t w : ℕ) := Fin t × cell k k w

def board (k t w : ℕ) :=
  layer (Fin t) (solutions k (dim k w) (choices (dim k w) k) w (copies (dim k w) k))

def cost (k t w : ℕ) := (forbidden k (board k t w)).card

theorem board_shape (hk : 2 ≤ k) (hw : 5 ≤ w) : Shape k (dim k w) w k :=
  ⟨by omega,le_rfl,hw,le_rfl⟩

theorem board_uniform (hk : 2 ≤ k) : Uniform k (fun Z => Z ∈ board k t w) :=
  layer_uniform (solution_uniform hk)

theorem board_appears (hk : 2 ≤ k) (hw : 5 ≤ w) :
    Appears k (fun Z => Z ∈ board k t w) := by
  have h := board_shape hk hw
  have hs : k ≤ height (dim k w) k := by
    have hb := h.big.2.1
    exact (Nat.le_of_succ_le hb).trans (Nat.le_self_pow (by omega) _)
  exact layer_appears (solution_appears hk (choices_pos _ _) (copies_pos _ _)
    (hs.trans h.visible_ge))

theorem board_nonempty (hk : 2 ≤ k) : (board k t w).Nonempty := by
  refine ⟨∅,(board_uniform hk _).mpr ?_⟩
  intro U hu he
  have hh := card_le_card hu
  rw [card_empty,he] at hh
  omega

theorem board_cost (hk : 2 ≤ k) (hw : 5 ≤ w) (t : ℕ) :
    t*Fintype.card (labels k k w) ≤ cost k t w ∧
    fieldSize (dim k w)*cost k t w ≤
      (fieldSize (dim k w)+overhead k)*(t*Fintype.card (labels k k w)) := by
  have h₁ := input_size hk (board_shape hk hw) (Fin t)
  have h₂ := essential (I:=Fin t) (d:=dim k w) (g:=choices (dim k w) k)
    (l:=copies (dim k w) k) (w:=w) (show 0 < k by omega)
  rw [Fintype.card_fin] at h₁ h₂
  exact ⟨h₂,h₁⟩

theorem one_piece (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β)
    (hgap : 512*((k:ℝ)+1) ≤ β*w)
    {S W : Finset (Finset (Board k t w))} (hc : Controlled S W)
    (hs : (S.card:ℝ) ≤ (1-β)*t*Fintype.card (labels k k w)) :
    Inaccurate (recallFee k t w β) (precisionFee k t w β) (board k t w) W := by
  obtain ⟨r,ha,hr⟩ := admissible_exists k t hb hgap
  have h := board_shape hk hw
  have hm := ha.many
  have hh := copies_pos (dim k w) k
  have he := raw_bound (I:=Fin t) (r:=r) (β:=β) hk h (by simpa using ha) hc (by simpa using hs)
  rw [Fintype.card_fin] at he
  exact to_inaccurate (by positivity) (recallFee_le h.kp hm hr) (precision_le h hr) he

theorem relative_cost (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    {W : Finset (Finset (Board k t w))}
    (hW : cheap W ((1-2*β)*cost k t w)) :
    Inaccurate (recallFee k t w β) (precisionFee k t w β) (board k t w) W := by
  obtain ⟨S,hc,h₀⟩ := hW
  have hm := ratio_bound (field_pos _) he hb' (board_cost hk hw t).2 h₀
  rw [Nat.cast_mul,← mul_assoc] at hm
  exact one_piece hk hw hb hgap hc hm

end
end Robust.Explicit

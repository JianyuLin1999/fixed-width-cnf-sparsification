import RetentionCount

/-!
# An error bound after discarding every short, legal positive support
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


variable [Fintype I] [DecidableEq I] {β : ℝ}

theorem raw_relevant (hk : 2 ≤ k) (h : Shape k d w k)
    (a : Admissible k (Fintype.card I) w r β)
    {S W : Finset (Finset (I × Var k d (choices d k) w (copies d k)))}
    (hw : Controlled S W)
    (hs : ((relevant k (layer I (solutions k d (choices d k) w (copies d k))) S).card:ℝ) ≤
      (1-β)*Fintype.card I*Fintype.card (Core k d (choices d k))) :
    let Z := layer I (solutions k d (choices d k) w (copies d k))
    ((W ∩ Z).card:ℝ) ≤ penaltyRate k (Fintype.card I) r * Z.card +
      ((W \ Z).card:ℝ) / (copies d k:ℝ)^r := by
  have ha : (1:ℝ) ≤ copies d k := by exact_mod_cast copies_pos d k
  apply relevant_count hk (choices_pos d k) ha (ample_weight h) hw (q:=rate d k)
  intro B _
  exact certificate h a ((Nat.cast_le.mpr (footprint_small B _)).trans hs)

variable {t : ℕ}

theorem relevant_piece (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    {W S : Finset (Finset (Board k t w))} (hc : Controlled S W)
    (hW : ((relevant k (board k t w) S).card:ℝ) ≤ (1-2*β)*cost k t w) :
    Inaccurate (recallFee k t w β) (precisionFee k t w β) (board k t w) W := by
  obtain ⟨r,ha,hr⟩ := admissible_exists k t hb hgap
  have h := board_shape hk hw
  have hh := copies_pos (dim k w) k
  have hm := ratio_bound (field_pos _) he hb' (board_cost hk hw t).2 hW
  rw [Nat.cast_mul,← mul_assoc] at hm
  have hu := raw_relevant (I:=Fin t) (r:=r) (β:=β) hk h (by simpa using ha) hc (by simpa only [board,Fintype.card_fin] using hm)
  rw [Fintype.card_fin] at hu
  exact to_inaccurate (by positivity) (recallFee_le h.kp ha.many hr) (precision_le h hr) hu

end
end Robust.Explicit

import PivotSample

/-!
# How frequently a fixed set occurs in a random set
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


theorem sample_le (hn : 0 < n) (hs : s ≤ m) (T : Finset (Fin n)) :
    ((above s T).card : ℝ) ≤ (layer n s).card * ((m:ℝ) / n)^T.card := by
  induction T using Finset.induction_on with
  | empty => simp [above]
  | @insert v T hv ih =>
    rw [card_insert_of_notMem hv,pow_succ,←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have h := (sample_step s hv).trans (Nat.mul_le_mul_left _ hs)
    exact_mod_cast h

def abundant (G : Host n) (d s : ℕ) : Prop :=
  3 * (layer n s).card ≤ 4 * ((layer n s).filter (available G d)).card

theorem layer_pos (hs : s ≤ n) : 0 < (layer n s).card := by
  apply card_pos.mpr
  exact powersetCard_nonempty.mpr (by simpa using hs)

theorem abundant_le (ha : abundant G d s) :
    3 * ((layer n s).card:ℝ) ≤ 4 * ((layer n s).filter (available G d)).card := by
  unfold abundant at ha
  exact_mod_cast ha

theorem abundant_some (hs : s ≤ n) (ha : abundant G d s) :
    ∃ U, available G d U ∧ U.card = s := by
  have hp := layer_pos hs
  unfold abundant at ha
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < ((layer n s).filter (available G d)).card by omega)
  exact ⟨U,(mem_filter.mp hu).2,(mem_powersetCard.mp (mem_filter.mp hu).1).2⟩

end
end Flagship.Containers.Routing.Universality.Pivot

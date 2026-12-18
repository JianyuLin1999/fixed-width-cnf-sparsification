import BistarCriterion
import ParityBlocks

/-!
# Two types of neighbours when adding a block
-/
namespace Flagship.Binary.Stars.Balance
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {b t L : ℕ} {w w' : Pattern t b} {o : Option (Fin b)} {a : Fin b}
variable {S T : Finset (Assignment (t*b))} {r : ℝ}
local notation "rd" => Multiplicity.read
local notation "atp" => Multiplicity.pos

def put (o : Option (Fin b)) (w : Pattern t b) : Pattern (t+1) b := Fin.cons o w

theorem front (o : Option (Fin b)) (w : Pattern t b) (a : Fin b) :
    rd (put o w) (atp 0 a) = decide (o ≠ some a) := by
  apply Bool.eq_iff_iff.mpr
  simp [put]

theorem back (o : Option (Fin b)) (w : Pattern t b) (i : Fin t) (a : Fin b) :
    rd (put o w) (atp i.succ a) = rd w (atp i a) := by
  apply Bool.eq_iff_iff.mpr
  simp [put]

theorem lift_step (h : Near (rd w) (rd w')) (o : Option (Fin b)) :
    Near (rd (put o w)) (rd (put o w')) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,a,rfl⟩ := positions i
  refine ⟨atp u.succ a,?_⟩
  funext i
  obtain ⟨v,d,rfl⟩ := positions i
  cases v using Fin.cases with
  | zero =>
    rw [toggle_else (by simp [Ne.symm (Fin.succ_ne_zero u)]),front,front]
  | succ v =>
    have h' := congrFun hi (atp v d)
    by_cases he : atp v d = atp u a
    · obtain ⟨rfl,rfl⟩ := Multiplicity.pos_eq.mp he
      rw [toggle_here,back,back]
      rwa [toggle_here] at h'
    have hn : atp v.succ d ≠ atp u.succ a := by simpa [pos_eq] using he
    rw [toggle_else hn,back,back]
    rwa [toggle_else he] at h'

theorem turn (w : Pattern t b) (a : Fin b) :
    Near (rd (put none w)) (rd (put (some a) w)) := by
  refine ⟨atp 0 a,?_⟩
  funext i
  obtain ⟨v,d,rfl⟩ := positions i
  cases v using Fin.cases with
  | zero =>
    by_cases he : d = a
    · subst d
      rw [toggle_here,front,front]
      simp
    rw [toggle_else (by simp [he]),front,front]
    simp [Ne.symm he]
  | succ v => rw [toggle_else (by simp),back,back]

def tone (w : Pattern t b) := charge (rd w)

theorem put_none (w : Pattern t b) : tone (put none w) = tone w := by
  simp only [tone,word_sign]
  rw [Fin.prod_univ_succ]
  simp [put,v]

theorem put_leaf (w : Pattern t b) (a : Fin b) :
    tone (put (some a) w) = -tone w := by
  rw [←put_none w]
  exact opposite (turn w a)

end
end Flagship.Binary.Stars.Balance

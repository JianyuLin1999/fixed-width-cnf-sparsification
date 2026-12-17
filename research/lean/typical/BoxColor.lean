import BoxTilt

/-!
# Weights for fresh, previously covered, and forbidden cells
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]


inductive Color
  | red | blue | white
  deriving DecidableEq

instance : Fintype Color := ⟨{.red,.blue,.white},fun x => by cases x <;> simp⟩

open Color Real

/-- The white mass stays fixed. The red mass decreases as more cells are covered. -/
structure State where
  p : ℝ
  a : ℝ
  red_pos : 0 < p
  white_pos : 0 < a
  total : p+a ≤ 1

namespace State
variable (t : State)

def θ := t.p+t.a
def rate := log (t.θ/t.p)

theorem θ_pos : 0 < t.θ := add_pos t.red_pos t.white_pos
theorem θ_le : t.θ ≤ 1 := t.total
theorem lpos : 0 < t.rate :=
  log_pos ((one_lt_div t.red_pos).mpr (lt_add_of_pos_right _ t.white_pos))

theorem expo : exp t.rate = t.θ/t.p := exp_log (div_pos t.θ_pos t.red_pos)

def atColor : Color → ℝ
  | red => t.p
  | blue => 1-t.θ
  | white => t.a

def colors : Law Color :=
  ⟨t.atColor,by
    intro i
    cases i
    · exact t.red_pos.le
    · exact sub_nonneg.mpr t.θ_le
    · exact t.white_pos.le,by
    have e : (univ:Finset Color) = {red,blue,white} := by ext i; cases i <;> simp
    rw [e]
    simp [atColor,θ]
    ring⟩

theorem average (f : Color → ℝ) :
    t.colors.E f = t.p * f red + (1-t.θ)*f blue + t.a*f white := by
  have e : (univ:Finset Color) = {red,blue,white} := by ext i; cases i <;> simp
  rw [Law.E,e]
  simp [colors,atColor,add_assoc]

def w : Color → ℝ
  | red => exp t.rate
  | blue => 1
  | white => 0

theorem wnn (x : Color) : 0 ≤ t.w x := by cases x <;> unfold w <;> positivity
theorem wle (x : Color) : t.w x ≤ exp t.rate := by
  cases x
  · exact le_rfl
  · exact one_le_exp t.lpos.le
  · exact (exp_pos _).le

theorem identity : t.p * exp t.rate = t.θ := by rw [expo,mul_div_cancel₀ _ t.red_pos.ne']

theorem norm : t.colors.E t.w = 1 := by rw [average]; simp [w,t.identity]

theorem tilted : (t.colors.tilt t.w t.wnn t.norm).E (fun z => flag (z = red)) = t.θ := by
  unfold Law.E Law.tilt
  simp only [mul_assoc]
  change t.colors.E (fun x => t.w x * flag (x = red)) = _
  rw [average]
  simp [w,t.identity]

end State

end
end Typical.Boxes

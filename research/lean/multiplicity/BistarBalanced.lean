import BistarSums

/-!
# Normalized matching between the two parity classes of every star product
-/
namespace Flagship.Binary.Stars.Balance
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {b t L : ℕ} {w w' : Pattern t b} {o : Option (Fin b)} {a : Fin b}
variable {S T : Finset (Assignment (t*b))} {r : ℝ}
local notation "rd" => Multiplicity.read
local notation "atp" => Multiplicity.pos

def Across (f g : Pattern t b → ℝ) :=
  ∀ w w', Near (rd w) (rd w') → f w ≤ g w'

theorem slices {f g : Pattern (t+1) b → ℝ} (h : Across f g) (o : Option (Fin b)) :
    Across (slice f o) (slice g o) := fun _ _ he => h _ _ (lift_step he o)

theorem forward {f g : Pattern (t+1) b → ℝ} (h : Across f g) (r : ℝ) :
    b*side r (slice f none) ≤ ∑ a, side r (slice g (some a)) := by
  have hh := sum_le_sum (s:=univ) (fun a _ => side_le (r:=r) (f:=slice f none)
    (g:=slice g (some a)) (fun w => h _ _ (turn w a)))
  simpa using hh

theorem reverse {f g : Pattern (t+1) b → ℝ} (h : Across f g) (r : ℝ) :
    (∑ a, side r (slice f (some a))) ≤ b*side r (slice g none) := by
  have hh := sum_le_sum (s:=univ) (fun a _ => side_le (r:=r) (g:=slice g none)
    (f:=slice f (some a)) (fun w => h _ _ (turn w a).symm))
  simpa using hh

theorem normalized (t b : ℕ) (r : ℝ) (f g : Pattern t b → ℝ) (h : Across f g) :
    mass t b (-r) * side r f ≤ mass t b r * side (-r) g := by
  induction t generalizing r with
  | zero =>
    have hh (w : Pattern 0 b) : tone w = 1 := by simp [tone,word_sign]
    by_cases hr : r = 1
    · norm_num [side,mass,hr,hh]
    simp [side,mass,hh,Ne.symm hr]
  | succ t ih =>
    have he := ih r _ _ (slices h none)
    have hi := sum_le_sum (s:=univ) (fun a _ => ih (-r) _ _ (slices h (some a)))
    simp only [neg_neg,←mul_sum] at hi
    rw [add_mass,add_mass,add_side,add_side,neg_neg]
    exact transfer (mass_nonneg ..) (mass_nonneg ..) (Nat.cast_nonneg b) he hi
      (forward h r) (reverse h (-r))

end
end Flagship.Binary.Stars.Balance

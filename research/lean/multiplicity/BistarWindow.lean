import BistarSaving

/-!
# A uniform window including the rounding error from grouping the blocks
-/
namespace Flagship.Binary.Stars.Repetition
open Finset Function Rate Multiplicity
open scoped Classical
noncomputable section
variable {n m k b t u s r i j : ℕ} {G : CNF n} {A : Assignment n}
variable {F : Fin i → CNF (t*b)} {H : Fin j → CNF (u*b)}
local notation "place" => Multiplicity.pos
open Filter Topology Real

theorem third_pos : 0 < log 3 := log_pos (by norm_num)

theorem bottom (hb : 2 ≤ b) (t : ℕ) :
    (t:ℝ)*2 ≤ (saving t b+1 : ℝ) * (((b:ℝ)+1)*log 3 + 2) := by
  have hp := third_pos
  have h₀ := unit_pos b
  have h₁ : t < (saving t b+1)*unit b := (Nat.div_lt_iff_lt_mul h₀).mp
    (Nat.lt_succ_of_le (lower hb t))
  have h₂ : (t:ℝ) < ((saving t b:ℝ)+1)*(unit b:ℝ) := by exact_mod_cast h₁
  have h₃ : (unit b:ℝ) ≤ (((b:ℝ)+1)*log 3)/2 + 1 := (Nat.ceil_lt_add_one
    (by positivity : (0:ℝ) ≤ (((b:ℝ)+1)*log 3)/2)).le
  linarith [mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ saving t b+1 by positivity)]

def lowerRate (b : ℕ) := 2/(log 3 + (log 3+2)/(b:ℝ))
def upperRate (b : ℕ) := 2/(log 3 - log 3/(b:ℝ))
def achieved (t b : ℕ) := (b:ℝ)*saving t b/t

theorem bottom_rate (hb : 2 ≤ b) (ht : 0 < t) :
    lowerRate b - (b:ℝ)/t ≤ achieved t b := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hh : 0 < (b:ℝ) := by linarith
  have hu := third_pos
  rw [sub_le_iff_le_add,achieved,lowerRate,← add_div]
  have ht' := bottom hb t
  field_simp
  linarith

theorem top_rate (hb : 2 ≤ b) (ht : 0 < t) : achieved t b ≤ upperRate b := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hh : 0 < (b:ℝ) := by linarith
  have hu := third_pos
  have hp : 0 < (b:ℝ)-1 := by linarith
  have h₁ : 0 < log 3 - log 3/(b:ℝ) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hh]
    nlinarith
  have h₂ := top hb t
  rw [←mul_div_assoc,le_div_iff₀ hp] at h₂
  rw [achieved,upperRate]
  field_simp
  linarith

end
end Flagship.Binary.Stars.Repetition

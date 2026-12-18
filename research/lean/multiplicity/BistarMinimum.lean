import BistarSharp

/-!
# Closed expression for the least load at one saved clause
-/
namespace Flagship.Binary.Stars.Balance
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {b t L : ℕ} {w w' : Pattern t b} {o : Option (Fin b)} {a : Fin b}
variable {S T : Finset (Assignment (t*b))} {r : ℝ}
local notation "rd" => Multiplicity.read
local notation "atp" => Multiplicity.pos

def leastLoad (t b : ℕ) : ℕ :=
  ⌈(((b:ℝ)+1)^t + |1-(b:ℝ)|^t) / (2*(((b:ℝ)+1)^t - |1-(b:ℝ)|^t))⌉₊

theorem least_iff (ht : 0 < t) (hb : 0 < b) :
    (L:ℝ) ∈ prices t b 1 ↔ leastLoad t b ≤ L := by
  have hh : (0:ℝ) < b := by exact_mod_cast hb
  have hu : |1-(b:ℝ)|^t < ((b:ℝ)+1)^t :=
    pow_lt_pow_left₀ (abs_lt.mpr (by constructor <;> linarith)) (abs_nonneg _) ht.ne'
  rw [product_test,leastLoad,Nat.ceil_le,div_le_iff₀ (by linarith : (0:ℝ) <
      2*(((b:ℝ)+1)^t - |1-(b:ℝ)|^t))]
  ring_nf

theorem exact_one (ht : 0 < t) (hb : 0 < b) :
    IsLeast (prices t b 1) (leastLoad t b : ℝ) := by
  refine ⟨(least_iff ht hb).mpr le_rfl,?_⟩
  rintro x ⟨m,F,hf,hl⟩
  have hx : 0 ≤ x := (Nat.cast_nonneg _).trans (hl (fun _ => true))
  have he : (↑⌊x⌋₊:ℝ) ∈ prices t b 1 := by
    exact ⟨m,F,hf,fun A => by exact_mod_cast Nat.le_floor (hl A)⟩
  exact (Nat.cast_le.mpr ((least_iff ht hb).mp he)).trans (Nat.floor_le hx)

end
end Flagship.Binary.Stars.Balance

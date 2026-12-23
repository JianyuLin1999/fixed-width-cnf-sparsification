import SoftTwin

/-!
# Base two iterated logarithms of finite ranks
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l h i j s z : ℕ}

/-- Level zero has value one. Each further step raises two to the previous value. -/
def tower : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^tower k

theorem level (k : ℕ) : tower (k+1) = 2^tower k := rfl

theorem rising : StrictMono tower :=
  strictMono_nat_of_lt_succ fun k => by rw [level];exact Nat.lt_two_pow_self

theorem level_floor (k : ℕ) : k+1 ≤ tower k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (rising (Nat.lt_succ_self k)))

theorem positive_level (k : ℕ) : 0 < tower k := lt_of_lt_of_le (Nat.succ_pos _) (level_floor _)

theorem level_exists (r : ℕ) : ∃ k, r ≤ tower k := ⟨r,(Nat.le_succ _).trans (level_floor _)⟩

/-- The least number of binary logarithms needed to get down to at most one. -/
def height (r : ℕ) := Nat.find (level_exists r)

theorem tower_height (r : ℕ) : r ≤ tower (height r) := Nat.find_spec (level_exists r)

theorem height_le : height r ≤ h ↔ r ≤ tower h :=
  ⟨fun hp => (tower_height r).trans (rising.monotone hp),
    fun hp => Nat.find_min' (level_exists r) hp⟩

theorem height_le_self (r : ℕ) : height r ≤ r :=
  height_le.mpr ((Nat.le_succ _).trans (level_floor _))

theorem mono_height (h : i ≤ j) : height i ≤ height j :=
  height_le.mpr (h.trans (tower_height _))

theorem high_iff : h < height r ↔ tower h < r := lt_iff_lt_of_le_iff_le height_le

theorem after (h₂ : 2 ≤ h) : 4 ≤ tower h := (show 4 ≤ tower 2 by decide).trans
  (rising.monotone h₂)

theorem square_le (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith

end
end Flagship.Containers.Routing.Soft.Families

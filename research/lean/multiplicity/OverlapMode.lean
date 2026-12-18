import OverlapSphere

/-!
# An elementary lower bound for the mass at the binomial mean
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

def term (t s j : ℕ) :=
  (s:ℝ)^j * ((t:ℝ)-s)^(t-j) * (t.choose j:ℝ)

theorem term_nn (hs : s ≤ t) (j : ℕ) : 0 ≤ term t s j := by
  have he : (0:ℝ) ≤ t-(s:ℝ) := by exact_mod_cast sub_nonneg.mpr (show (s:ℤ) ≤ (t:ℤ) by omega)
  unfold term
  positivity

theorem step (hj : j < t) (s : ℕ) :
    ((j:ℝ)+1)*term t s (j+1) - (j+1)*term t s j =
      ((s:ℝ)^j * ((t:ℝ)-s)^(t-(j+1)) * (t.choose j:ℝ)) *
      ((t:ℝ)*((s:ℝ)-j-1)+s) := by
  have he : (t.choose (j+1):ℝ) * (j+1) = (t.choose j:ℝ) * ((t:ℝ)-j) := by
    rw [←Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq t j
  unfold term
  rw [pow_succ,show t-j=t-(j+1)+1 by omega,pow_succ]
  linear_combination ((s:ℝ)^j * (s:ℝ) * ((t:ℝ)-s)^(t-(j+1))) * he

theorem direction (hs : s ≤ t) (hj : j < t) :
    (j < s → term t s j ≤ term t s (j+1)) ∧
    (s ≤ j → term t s (j+1) ≤ term t s j) := by
  have hh := step hj s
  have h₀ : (s:ℝ) ≤ t := by exact_mod_cast hs
  have h₁ := sub_nonneg.mpr h₀
  have hp : (0:ℝ) < j+1 := by positivity
  constructor
  · intro hl
    apply le_of_mul_le_mul_left _ hp
    rw [←sub_nonneg,hh]
    have hj' : (j:ℝ)+1 ≤ s := by exact_mod_cast hl
    have h₂ : 0 ≤ (s:ℝ)-j-1 := by linarith
    positivity
  intro hl
  apply le_of_mul_le_mul_left _ hp
  rw [←sub_nonpos,hh]
  have hj' : (s:ℝ) ≤ j := by exact_mod_cast hl
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α:=ℝ) t)])

theorem peak (hs : s ≤ t) (hj : j ≤ t) : term t s j ≤ term t s s := by
  rcases le_total j s with hl|hl
  · suffices h : ∀ i ≤ s, term t s i ≤ term t s s from h j hl
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact le_trans ((direction hs (by omega : i < t)).1 hi) ih
  induction j,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact le_trans ((direction hs (by omega : j < t)).2 hj') (ih (by omega))

theorem mode (hs : s ≤ t) :
    (t:ℝ)^t ≤ (t+1)*term t s s := by
  have h : (t:ℝ)^t = ∑ j ∈ range (t+1),term t s j := by
    simpa [term] using add_pow (s:ℝ) ((t:ℝ)-s) t
  rw [h]
  refine (sum_le_sum fun j h => peak hs (Nat.le_of_lt_succ (mem_range.mp h))).trans ?_
  simp

end
end Flagship.Binary.Multiplicity

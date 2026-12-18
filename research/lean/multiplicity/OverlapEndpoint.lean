import OverlapConvert
import OverlapLower

/-!
# Exact ambiguity at the maximum clause saving for even blocks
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

def pairs (b : ℕ) : Palette (b*2) b where
  left i := finProdFinEquiv (i,0)
  right i := finProdFinEquiv (i,1)
  diff := fun _ => by simp

theorem every_pair (d : Fin (b*2)) : ∃ i, (pairs b).meets i d := by
  obtain ⟨i,j,rfl⟩ := positions d
  refine ⟨i,?_⟩
  fin_cases j <;> simp [Palette.meets,pairs,pos]

theorem attainable (hb : 0 < b) (t : ℕ) :
    ∃ n, ∃ C : Fin n → CNF (t*(b*2)), Scheme C t ∧ Bounded C ((b:ℝ)^t) :=
  (pairs b).all_rows (by positivity) every_pair t

theorem exact_endpoint (hb : 0 < b) (t : ℕ) :
    IsLeast {L : ℝ | ∃ n, ∃ C : Fin n → CNF (t*(b*2)), Scheme C t ∧ Bounded C L}
      ((b:ℝ)^t) := by
  refine ⟨attainable hb t,?_⟩
  rintro L ⟨_,C,h,hl⟩
  have ht := h.endpoint hl
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow] at ht
  exact le_of_mul_le_mul_right ht (by positivity)

theorem gap {C : Fin m → CNF (t*4)} (ht : 0 < t) (h : Scheme C t) : ¬ Bounded C 1 := by
  intro hl
  have he := h.endpoint hl
  norm_num at he
  exact (not_lt_of_ge he) (pow_lt_pow_left₀ (show (2:ℝ) < 4 by norm_num)
    (by norm_num) ht.ne')

end
end Flagship.Binary.Multiplicity

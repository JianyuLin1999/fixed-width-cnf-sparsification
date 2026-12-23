import BlockPairs

/-!
# A comparison between independent literals and one Boolean assignment
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

variable {L M K : Graph (Lit V)} {P' Q' R' : Finset (Lit V)}
variable {c' g' f' : Finset (Lit V) → ℝ}

theorem one_pair (hp : Valid p) (hf : opposite f') (hv : v ∉ W) :
    mean (literals (insert v W)) (bias p) f' ≤
      (1 - p v) * mean (literals W) (bias p) (fun Q => f' (insert (v,false) Q)) +
      p v * mean (literals W) (bias p) (fun Q => f' (insert (v,true) Q)) := by
  have ht : (v,true) ∉ insert (v,false) (literals W) := by simp [allowed,hv]
  have hu : (v,false) ∉ literals W := by simp [allowed,hv]
  have h := Rounding.compare (W:=literals W) (valid_bias hp)
    (g:=fun Q => f' (insert (v,true) (insert (v,false) Q)) + f' Q)
    (h:=fun Q => f' (insert (v,true) Q) + f' (insert (v,false) Q)) (fun Q _ => hf v Q)
  rw [Rounding.both,Rounding.both] at h
  rw [add_literals,expose ht,expose hu,expose hu]
  simp only [bias,↓reduceIte,Bool.false_eq_true] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (hp v).1 (sub_nonneg.mpr (hp v).2))]

theorem compare_literals (hp : Valid p) (hf : opposite f') (W : Finset V) :
    mean (literals W) (bias p) f' ≤ mean W p (fun Q => f' (truth W Q)) := by
  induction W using Finset.induction_on generalizing f' with
  | empty => simp [mean,weight,literals,truth]
  | @insert v W hv ih =>
    have h₀ := ih (opposite_insert hf (v,false))
    have h₁ := ih (opposite_insert hf (v,true))
    refine (one_pair hp hf hv).trans ?_
    rw [expose hv]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hp v).2)
      exact h₀.trans_eq (sum_congr rfl fun Q hQ => by
        simp only [choose_false (show v ∉ Q from fun h => hv (mem_powerset.mp hQ h))])
    · simpa only [choose_true hv] using mul_le_mul_of_nonneg_left h₁ (hp v).1

end
end Flagship.Containers.Routing.Transversal

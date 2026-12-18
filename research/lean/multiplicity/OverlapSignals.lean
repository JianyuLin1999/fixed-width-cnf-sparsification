import OverlapFace

/-!
# Counting all preimages of a pattern in one piece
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

def Ticket (G : CNF (t*b)) (z : Word t b) (w : Pattern t b) :=
  ∃ J, Face G z J ∧ Shrinks z J w

theorem Ticket.allowed (h : Ticket G z w) : read w ∈ sol G := by
  obtain ⟨J,hj,hw⟩ := h
  exact hj.valid _ hw

def gate (G : CNF (t*b)) (w : Pattern t b) (u : Fin t) (a : Fin b) :=
  w u = some a ∨ (w u = none ∧ a ∈ options G w u)

def mult (o : Option (Fin b)) : ℝ := if o = none then 2 else 1

theorem mult_nn (o : Option (Fin b)) : 0 ≤ mult o := by unfold mult; split <;> norm_num

theorem Ticket.gate_le (h : Ticket G z w) (u : Fin t) :
    (∑ a : Fin b, if gate G w u a then (1:ℝ) else 0) ≤ mult (w u) := by
  obtain ⟨J,hj,hw⟩ := h
  rcases hw u with hu|⟨hh,hu⟩
  · simp [gate,mult,hu]
  have hc := hj.narrow u hh w hu
  simp [gate,mult,hu]
  exact_mod_cast hc

theorem Ticket.opens (h : Ticket G z w) (u : Fin t) : gate G w u (z u) := by
  obtain ⟨J,hj,hw⟩ := h
  rcases hw u with hu|⟨_,hu⟩
  · exact Or.inl hu
  exact Or.inr ⟨hu,hj.available hw _⟩

theorem count_words (G : CNF (t*b)) (w : Pattern t b) :
    (∑ z : Word t b, if Ticket G z w then (1:ℝ) else 0) ≤ ∏ u, mult (w u) := by
  by_cases h : ∃ z, Ticket G z w
  · obtain ⟨z,hz⟩ := h
    refine le_trans ?_ (prod_le_prod (s:=univ)
      (fun u _ => ?_) (fun u _ => hz.gate_le u))
    · rw [Fintype.prod_sum]
      apply sum_le_sum
      intro x _
      split
      next he => simp [he.opens]
      exact prod_nonneg fun u _ => by split <;> norm_num
    exact sum_nonneg fun a _ => by split <;> norm_num
  push Not at h
  simp only [if_neg (h _),sum_const_zero]
  exact prod_nonneg fun u _ => mult_nn _

end
end Flagship.Binary.Multiplicity

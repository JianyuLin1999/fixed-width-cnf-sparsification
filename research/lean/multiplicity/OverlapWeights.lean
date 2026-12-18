import OverlapSignals

/-!
# Giving separate weights to retained and erased symbols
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

def mass (x y : ℝ) (o : Option (Fin b)) : ℝ := if o = none then y else x

def weight (x y : ℝ) (w : Pattern t b) := ∏ u, mass x y (w u)

theorem nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (w : Pattern t b) : 0 ≤ weight x y w :=
  prod_nonneg fun _ _ => by unfold mass; split <;> assumption

def transfer (x y : ℝ) (G : CNF (t*b)) (z : Word t b) (w : Pattern t b) : ℝ :=
  if Ticket G z w then weight x y w else 0

theorem transfer_nn (hx : 0 ≤ x) (hy : 0 ≤ y)
    (G : CNF (t*b)) (z : Word t b) (w : Pattern t b) : 0 ≤ transfer x y G z w := by
  unfold transfer; split
  · exact nonneg hx hy _
  exact le_rfl

def localWeight (x y : ℝ) (z : Word t b) (J : Finset (Fin t)) (u : Fin t)
    (o : Option (Fin b)) : ℝ :=
  if o = some (z u) ∨ (u ∈ J ∧ o = none) then mass x y o else 0

theorem local_sum (x y : ℝ) (z : Word t b) (J : Finset (Fin t)) (u : Fin t) :
    ∑ o, localWeight x y z J u o = if u ∈ J then x+y else x := by
  rw [Fintype.sum_option]
  by_cases h : u ∈ J <;> simp [localWeight,mass,h,add_comm]

theorem local_total (x y : ℝ) (z : Word t b) (J : Finset (Fin t)) :
    ∑ w : Pattern t b, ∏ u, localWeight x y z J u (w u) =
      x^(t-J.card) * (x+y)^J.card := by
  rw [←Fintype.prod_sum]
  simp_rw [local_sum]
  rw [←prod_sdiff (subset_univ J)]
  rw [prod_congr rfl (g:=fun _ => x)
    (fun _ h => if_neg (mem_sdiff.mp h).2),
    prod_congr (s₁:=J) rfl (g:=fun _ => x+y) (fun _ h => if_pos h)]
  simp [card_sdiff_of_subset (subset_univ J)]

theorem Face.value (hf : Face G z J) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^(t-J.card)*(x+y)^J.card ≤ ∑ w : Pattern t b, transfer x y G z w := by
  rw [←local_total x y z J]
  apply sum_le_sum
  intro w _
  by_cases he : Shrinks z J w
  · have hh : Ticket G z w := ⟨_,hf,he⟩
    simp [localWeight,transfer,weight,hh,he _]
  simp only [Shrinks] at he
  push Not at he
  obtain ⟨u,h₁,h₂⟩ := he
  have hh : localWeight x y z J u (w u) = 0 := if_neg (by tauto)
  rw [prod_eq_zero (mem_univ u) hh]
  exact transfer_nn hx hy _ _ _

end
end Flagship.Binary.Multiplicity

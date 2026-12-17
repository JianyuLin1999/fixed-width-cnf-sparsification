import ConditionalTest

/-!
# Insertion identities without a stopping-rule hypothesis
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable [Fintype V] [DecidableEq V] {G : Graph V} {A F E E' D : Finset V}


omit [DecidableEq V] in
theorem pos (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G) (Y : Finset V) :
    0 ≤ mu p G Y :=
  div_nonneg (bWeight_nonneg hp hp' _ _) (zero_le_one.trans (Z_one_le hp hp' he))

theorem transfer (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G)
    (P : Finset V → Prop) (h : ∀ Y, P Y → Legal G Y) :
    prodAvg p univ (fun Y => mark (P Y)) =
      chance p G ∅ * avg (mu p G) (fun Y => mark (P Y)) := by
  have he' : (fun Y => mark (P Y)) = (fun Y => mark (Legal G Y)*mark (P Y)) := by
    funext Y
    by_cases hy : P Y <;> simp [hy,h Y]
  conv => lhs; rw [he']
  rw [loss_factor hp',normalizer hp',avg,mul_assoc]
  congr 1
  rw [mul_sum]
  have hZ := zero_lt_one.trans_le (Z_one_le hp hp' he)
  exact sum_congr rfl (fun Y _ => by rw [mu,← mul_assoc,mul_div_cancel₀ _ hZ.ne'])

theorem pin (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G)
    (F : Finset V) (P : Finset V → Prop) (h : ∀ Y, P Y → F ⊆ Y ∧ Legal G Y) :
    avg (mu p G) (fun Y => mark (P Y)) =
      p^F.card * avg (mu p G) (fun Y => mark (P (Y ∪ F))) := by
  have h₁ : ∀ Y, P (Y ∪ F) → Legal G Y := fun _ hy => (h _ hy).2.mono subset_union_left
  apply mul_left_cancel₀ (mass_pos hp hp' he).ne'
  rw [← transfer hp hp' he P (fun Y hy => (h Y hy).2),mul_left_comm (chance p G ∅),
    ← transfer hp hp' he _ h₁]
  exact force p F univ (subset_univ _) _ (fun Y hn => mark_false (fun hy => hn (h Y hy).1))

theorem contains (hp : 0 < p) (hp' : p < 1/2) (he : ∅ ∉ G) (F : Finset V) :
    avg (mu p G) (fun Y => mark (F ⊆ Y)) ≤ p^F.card := by
  let P := fun Y => F ⊆ Y ∧ Legal G Y
  have hh : avg (mu p G) (fun Y => mark (F ⊆ Y)) = avg (mu p G) (fun Y => mark (P Y)) := by
    refine sum_congr rfl fun Y _ => ?_
    by_cases ht : Legal G Y
    · simp [P,ht]
    simp [mu,bWeight,ht]
  rw [hh,pin hp hp' he F P (fun _ hh => hh)]
  apply mul_le_of_le_one_right (by positivity)
  refine (avg_mono (pos hp hp' he) (g:=fun _ => 1) ?_).trans (avg_const (mu_total hp hp' he) _).le
  intro Y
  unfold mark
  split <;> norm_num

end
end Flagship.Containers.Test

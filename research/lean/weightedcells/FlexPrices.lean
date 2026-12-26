import FlexLocal
import FlexOptimum

/-!
# An untruncated bound for every weighted residual
-/
namespace Flagship.Containers.Routing.WeightedCells
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {ι : Type v}
variable {H : Graph V} {S C T W I J U A B F X : Finset V} {v : V}
variable {w d β a b : V → ℝ} {t x y z : ℝ} {r : ℕ}

def load (w β : V → ℝ) (A : Finset V) := ∑ i ∈ A, β i * w i

omit [DecidableEq V] in
theorem base_add (w β : V → ℝ) (t : ℝ) (A : Finset V) :
    base w β t A + t*load w β A = t*∑ i ∈ A, w i := by
  unfold load base
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem section_eq (w : V → ℝ) (t : ℝ) (H : Graph V) (S A : Finset V) :
    Profile.survive (residual H S A) A w t =
      exp (-(t*∑ i ∈ A, w i)) * part w t H S A := by
  unfold Profile.survive Profile.mean part
  congr 1
  refine sum_congr rfl fun X hx => ?_
  simp only [okay,residual_legal (mem_powerset.mp hx)]

theorem residual_cost (hw : ∀ i, 0 ≤ w i) (ht : Erasure.scale r ≤ t) (h₁ : 1 ≤ r)
    (hs : Legal H S) (hr : ∀ E ∈ H, E.card ≤ r)
    (hl : base w β t A ≤ log (part w t H S A)) :
    ∃ G, Covers G (residual H S A) ∧
      Erasure.coefficient (5/12) r t * Fragments.price w G ≤ load w β A := by
  have ht₀ := (Erasure.scale_pos r).trans_le ht
  have hh : ranked (residual H S A) A r := residual_ok hs hr
  obtain ⟨G,hg,hc⟩ := cheapest hh.base hw
  have hu := Erasure.full_weight hw hh h₁ ht (price_nn hw G) hc
  rw [section_eq] at hu
  have he := (log_le_iff_le_exp (mul_pos (exp_pos _) (part_pos hw ht₀ hs A))).mpr hu
  rw [log_mul (exp_pos _).ne' (part_pos hw ht₀ hs A).ne',log_exp] at he
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ ht₀⟩
  linarith only [he,hl,base_add w β t A]

def Local (H : Graph V) (w β : V → ℝ) (c : ℝ) (T C : Finset V) : Prop :=
  ∀ A ⊆ C, ∃ G, Covers G (induced H A) ∧ Based G (A \ T) ∧
    c * Fragments.price w G ≤ load w β (A \ T)

end
end Flagship.Containers.Routing.WeightedCells

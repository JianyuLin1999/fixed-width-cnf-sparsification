import StackDisplay

/-!
# Accounting for the weights on all slots, including missing blocks
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

variable [Fintype I] [DecidableEq I]


omit [DecidableEq I] in
theorem flat_frozen (x : Sample I k d g w l) (a : Pattern I k w) :
    frozen (slots x) a ↔ ∀ i, frozen (live (x i)) (unfoldAt a i) := by
  simp only [frozen,Prod.forall,slots_mem,unfoldAt]

omit [DecidableEq I] in
theorem flat_weights (x : Sample I k d g w l) (a : Pattern I k w) :
    ∏ i, activeFee (x i) (unfoldAt a i) =
      if frozen (slots x) a then wt (pay g) a else 0 := by
  simp only [active_value,Fintype.prod_ite_zero,flat_frozen,wt,Fintype.prod_prod_type,unfoldAt]


theorem flatten_sum (x : Sample I k d g w l) (W : Finset (Finset (I × Var k d g w l))) :
    incorrect g (slots x) (readout x) W =
    ∑ a : I → Masks (Fin w) k, (∏ i, activeFee (x i) (a i)) *
      (if tagged (fun i => output (x i) (a i)) ∈ W then (1:ℝ) else 0) := by
  rw [incorrect,sum_filter]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ (fun a => ?_)
  change _ = (∏ i, activeFee (x i) (unfoldAt a i)) *
    (if readout x a ∈ W then (1:ℝ) else 0)
  rw [flat_weights]
  by_cases h : readout x a ∈ W <;> simp [h]

theorem correct_value (hk : 0 < k) {x : Sample I k d g w l} (hx : x ∈ world I k d g w l)
    (W : Finset (Finset (I × Var k d g w l))) :
    correct g (readout x) W =
    incorrect g (slots x) (readout x) (W ∩ layer I (solutions k d g w l)) := by
  rw [correct,incorrect,sum_filter,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have he : proper a ↔ readout x a ∈ layer I (solutions k d g w l) ∧ frozen (slots x) a := by
    refine ⟨fun h => ⟨stack_ok hk hx h,fun i _ => h i⟩,?_⟩
    rintro ⟨h₁,h₂⟩ i hi
    exact stack_failure hx a i (by by_contra hn; exact h₂ i hn hi) hi h₁
  by_cases h : proper a
  · simp [wt_legal,h,(he.mp h).1,(he.mp h).2]
  simp only [wt_legal,mem_inter,and_assoc,← he,h,and_false,ite_false]

theorem Renders.rows_test {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z]
    {Ω : Finset X} {μ : X → ℝ} {ν : X → Y → ℝ} {F : X → Y → Z} {T : Finset Z}
    (h : Renders Ω μ ν F T) (G : (I → Z) → ℝ) :
    (∑ x ∈ copiesOf I Ω, (∏ i, μ (x i)) *
      ∑ y : I → Y, (∏ i, ν (x i) (y i)) * G (fun i => F (x i) (y i))) =
    ∑ z ∈ copiesOf I T, G z := (h.product I).test G

theorem layer_count (A : Finset (Finset V)) (W : Finset (Finset (I × V))) :
    ∑ z ∈ copiesOf I A, (if tagged z ∈ W then (1:ℝ) else 0) =
      ((W ∩ layer I A).card:ℝ) := by
  rw [layer,inter_comm,← filter_mem_eq_inter,filter_image,card_image_of_injective _ tagged_inj]
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

theorem readout_count (hk : 0 < k) (hg : 1 ≤ g) (W : Finset (Finset (I × Var k d g w l))) :
    ∑ x ∈ world I k d g w l, measure x * incorrect g (slots x) (readout x) W =
      ((W ∩ layer I (extended k d g w l)).card:ℝ) := by
  have h := (mode_rule hk hg d w l).rows_test (I:=I)
    (fun z => if tagged z ∈ W then (1:ℝ) else 0)
  simp_rw [flatten_sum]
  refine Eq.trans h ?_
  convert layer_count (extended k d g w l) W using 1
  all_goals congr 6
  · funext z
    congr 1
  exact Subsingleton.elim _ _

end
end Robust.Explicit

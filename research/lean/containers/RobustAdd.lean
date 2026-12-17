import RobustOptimum

/-!
# Additivity of the loss on disjoint vertex sets
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

omit [DecidableEq V] in
theorem Based.empty_ok (hb : Based H W) : Legal H ∅ :=
  fun E he hs => (hb E he).1.ne_empty (subset_empty.mp hs)

theorem Based.mass (hb : Based H W) (ht : 0 ≤ t) : 0 < downMass t (Legal H) W := by
  simpa [sectionMass] using (zero_lt_one.trans_le (at_least_one ht hb.empty_ok W))

theorem legal_part (hb : Based H W) (hd : Disjoint W U) (hy : Y ⊆ U)
    (hx : Legal H X) : Legal H (X ∪ Y) := by
  intro E he hs
  apply hx E he
  intro v hv
  exact (mem_union.mp (hs hv)).resolve_right fun hh =>
    disjoint_left.mp hd ((hb _ he).2 hv) (hy hh)

theorem tensor_legal (ha : Based H W) (hd : Disjoint W U) (hb : Based A U)
    (hx : X ⊆ W) (hy : Y ⊆ U) :
    Legal (H ∪ A) (X ∪ Y) ↔ Legal H X ∧ Legal A Y := by
  constructor
  · intro h
    exact ⟨fun E he hs => h E (mem_union_left _ he) (hs.trans subset_union_left),
      fun E he hs => h E (mem_union_right _ he) (hs.trans subset_union_right)⟩
  · rintro ⟨h,h'⟩ E he
    rcases mem_union.mp he with hm|hm
    · exact legal_part ha hd hy h E hm
    · rw [union_comm]
      exact legal_part hb hd.symm hx h' E hm

theorem mass_product (ha : Based H W) (hd : Disjoint W U) (hb : Based A U) (t : ℝ) :
    downMass t (Legal (H ∪ A)) (W ∪ U) =
      downMass t (Legal H) W * downMass t (Legal A) U := by
  unfold downMass
  rw [split_cube hd,sum_mul]
  refine sum_congr rfl fun X hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  have hw := mem_powerset.mp hx
  have hu := mem_powerset.mp hy
  simp only [downWeight, tensor_legal ha hd hb hw hu,
    card_union_of_disjoint (hd.mono hw hu),pow_add]
  by_cases h : Legal H X <;> by_cases h' : Legal A Y <;> simp [h,h']

theorem loss_add (ha : Based H W) (hd : Disjoint W U) (hb : Based A U) (ht : 0 ≤ t) :
    loss t (H ∪ A) (W ∪ U) = loss t H W + loss t A U := by
  unfold loss
  rw [mass_product ha hd hb,Real.log_mul (ha.mass ht).ne' (hb.mass ht).ne',
    card_union_of_disjoint hd,Nat.cast_add]
  ring

end
end Flagship.Containers.Routing

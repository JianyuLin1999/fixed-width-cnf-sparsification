import ParityInequality
import OverlapBalance

/-!
# A solution-set obstruction for every disjoint union
-/
namespace Flagship.Binary.Parity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {n s m : ℕ} {W X U : Finset (Fin n)} {i j k : Fin n}
variable {G H : CNF n} {c e : Clause n} {a d : Bool} {A B : Assignment n}
variable {S T : Finset (Assignment n)}

def models (G : CNF n) : Finset (Assignment n) := univ.filter fun A => A ∈ sol G

@[simp] theorem model : A ∈ models G ↔ A ∈ sol G := by simp [models]

theorem bias (hw : width 2 G) (hs : G.card + s ≤ n) :
    (3:ℝ)^s * |subtotal (models G)| ≤ (models G).card := by
  have h : Region (models G) G univ :=
    ⟨fun _ => model.mp,fun _ _ _ hb _ => model.mpr hb⟩
  apply estimate _ _ _ _ h hw
  simpa using hs

open Multiplicity

theorem partition (C : Fin m → CNF n) (h : covered C = sol G) (hl : Bounded C 1)
    (hw : ∀ i, width 2 (C i)) (hs : ∀ i, (C i).card + s ≤ n) :
    (3:ℝ)^s * |subtotal (models G)| ≤ (models G).card := by
  have hu : models G = univ.biUnion (fun i => models (C i)) := by
    ext A
    simp only [model,← h,mem_biUnion,mem_univ,true_and]
    rfl
  have hd : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => models (C i)) := by
    intro i _ j _ he
    refine disjoint_left.mpr (fun A hi hj => he ?_)
    have hn : Multiplicity.load C A ≤ 1 := by exact_mod_cast hl A
    exact card_le_one.mp hn i (mem_filter.mpr ⟨mem_univ _,model.mp hi⟩) j
      (mem_filter.mpr ⟨mem_univ _,model.mp hj⟩)
  rw [hu,subtotal,sum_biUnion hd,card_biUnion hd,Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ 3^s)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => bias (hw i) (hs i)

end
end Flagship.Binary.Parity

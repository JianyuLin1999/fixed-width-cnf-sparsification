import SeriesBounds
import BinaryTree

/-!
# Simultaneous partitions and the two separate resource infima
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


/-- The comparison scale, in bits per observed variable. -/
def scale (ε : ℝ) := Real.log ε⁻¹ / (ε * Real.log 2)

def PartitionAt (ε D R : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ (2:ℝ)^(ε*n) ∧ covered G = sol F ∧
      (∀ i, Sized D R (G i)) ∧ ∀ i j x, x ∈ sol (G i) → x ∈ sol (G j) → i = j

def PeakAt (ε R : ℝ) : Prop :=
  ∃ P, PolyBound P ∧ ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, width 2 F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ P n * (2:ℝ)^(ε*n) ∧ covered G = sol F ∧
    ∀ i, width 2 (G i) ∧ ∀ l, (degree (G i) l : ℝ) ≤ R

theorem both (h : PartitionAt ε D R) : Feasible 2 ε D ∧ PeakAt ε R := by
  have hp : PolyBound (fun _ => 1) := ⟨1,0,zero_le_one,Eventually.of_forall fun _ => by simp⟩
  constructor
  · refine ⟨_,hp,?_⟩
    filter_upwards [h] with n hn
    intro F hf
    obtain ⟨M,G,hm,hc,hs,-⟩ := hn F hf
    exact ⟨M,G,by simpa, hc,fun i => ⟨(hs i).1,(hs i).2.1⟩⟩
  · refine ⟨_,hp,?_⟩
    filter_upwards [h] with n hn
    intro F hf
    obtain ⟨M,G,hm,hc,hs,-⟩ := hn F hf
    exact ⟨M,G,by simpa, hc,fun i => ⟨(hs i).1,(hs i).2.2⟩⟩

theorem Leaves.index {B : Finset (CNF n)} (h : Leaves S D R B) {z : ℝ}
    (hc : (B.card:ℝ) ≤ z) (hd : D ≤ x) (hr : R ≤ y) :
    ∃ (M : ℕ) (G : Fin M → CNF n), (M:ℝ) ≤ z ∧ covered G = S ∧
      (∀ i, Sized x y (G i)) ∧ ∀ i j a, a ∈ sol (G i) → a ∈ sol (G j) → i = j := by
  let e := B.equivFin.symm
  refine ⟨_,fun i => (e i).val,hc,?_,?_,?_⟩
  · ext a
    constructor
    · rintro ⟨i,hi⟩
      exact h.sound _ (e i).property hi
    · intro ha
      obtain ⟨G,hG,hg⟩ := h.complete a ha
      refine ⟨e.symm ⟨G,hG⟩,?_⟩
      simpa only [Equiv.apply_symm_apply] using hg
  · intro i
    obtain ⟨hw,hm,hu⟩ := h.size _ (e i).property
    exact ⟨hw, hm.trans (mul_le_mul_of_nonneg_left hd (by positivity)),
      fun l => (hu l).trans hr⟩
  intro i j a hi hj
  exact e.injective (Subtype.ext (h.unique _ (e i).property _ (e j).property a hi hj))

end
end Flagship.Binary

import SplitCube

/-!
# Realizing every incidence choice by a uniform family of positive clauses
-/
namespace Robust.Cube
open Finset
open scoped Classical
noncomputable section
variable {I V W A B : Type} {k n : ℕ}

structure Wires (k r : ℕ) (P : Side (Finset V) A) (s : A → Finset V) : Prop where
  uniform : Uniform k (fun Z => Z ∈ P.base)
  appears : Appears k (fun Z => Z ∈ P.base)
  width : ∀ a, (s a).card = r
  label : ∀ a Z, a ∈ P.label Z ↔ s a ⊆ Z

def wire (s : A → Finset V) (q : B → Finset W) (e : (I × A) × (I × B)) :=
  (s e.1.2).image (leftMap W e.1.1) ∪ (q e.2.2).image (rightMap V e.2.1)

variable {P : Side (Finset V) A} {Q : Side (Finset W) B}
  {s : A → Finset V} {q : B → Finset W} {r u : ℕ}

theorem wire_width (hp : Wires k r P s) (hq : Wires k u Q q)
    (e : (I × A) × (I × B)) : (wire s q e).card = r+u := by
  rw [wire,combined,hp.width,hq.width]

variable [Fintype I] [Fintype V] [Fintype W]

def actual (P : Side (Finset V) A) (Q : Side (Finset W) B) (H : Matrix (I × A) (I × B))
    (Z : Finset (Joint I V W)) :=
  divide I V W Z ∈ pairs (P.product I) (Q.product I) H

theorem wire_iff (hp : Wires k r P s) (hq : Wires k u Q q) (Z : Finset (Joint I V W))
    (e : (I × A) × (I × B)) :
    e ∈ incid (leftLabels (P.product I)) (rightLabels (Q.product I)) (divide I V W Z) ↔
      wire s q e ⊆ Z := by
  rcases e with ⟨⟨i,a⟩,⟨j,b⟩⟩
  simp only [incid,mem_product,leftLabels,rightLabels,Side.product,tagged_mem,left_divide,
    right_divide,wire,union_subset_iff,hp.label,hq.label,restrict_subset]
  simp [subset_iff]

theorem actual_iff (hp : Wires k r P s) (hq : Wires k u Q q)
    (H : Matrix (I × A) (I × B)) (Z : Finset (Joint I V W)) :
    actual P Q H Z ↔ ((∀ i, restrict (leftMap W i) Z ∈ P.base) ∧
      (∀ j, restrict (rightMap V j) Z ∈ Q.base)) ∧ (∀ e : ↥H, ¬ wire s q e.val ⊆ Z) := by
  simp only [actual,pairs,survivors,mem_filter,mem_product,Side.base_prod,left_divide,right_divide,
    disjoint_left,wire_iff hp hq]
  simp

theorem actual_uniform (hp : Wires k r P s) (hq : Wires k u Q q) (hk : r+u = k)
    (H : Matrix (I × A) (I × B)) : Uniform k (actual P Q H) := by
  rw [show actual P Q H = _ from funext fun Z => propext (actual_iff hp hq H Z)]
  apply Uniform.and
  · apply Uniform.and
    · exact Uniform.all (fun i => hp.uniform.restrict (left_inj i))
    exact Uniform.all (fun i => hq.uniform.restrict (right_inj i))
  exact Uniform.all fun e => uniform_clause ((wire_width hp hq e.val).trans hk)

theorem actual_appears (hp : Wires k r P s) (hq : Wires k u Q q)
    (H : Matrix (I × A) (I × B)) : Appears k (actual P Q H) := by
  rintro (⟨i,v⟩|⟨j,w⟩)
  · exact hp.appears.push (left_inj i) (Q:=actual P Q H)
      (fun Z h => ((actual_iff hp hq H Z).mp h).1.1 i) v
  exact hq.appears.push (right_inj j) (Q:=actual P Q H)
    (fun Z h => ((actual_iff hp hq H Z).mp h).1.2 j) w

end
end Robust.Cube

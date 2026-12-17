import LegalFrame
import TaggedBlocks

/-!
# Disjoint rows of the explicit formula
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


abbrev Sample (I : Type) (k d g w l : ℕ) := I → Mode k d g w l
abbrev Pattern (I : Type) (k w : ℕ) := Masks (I × Fin w) k

def world (I : Type) [Fintype I] [DecidableEq I] (k d g w l : ℕ) :=
  copiesOf I (modes k d g w l)
def measure (x : Sample I k d g w l) := ∏ i, fee (x i)
def slots (x : Sample I k d g w l) := tagged fun i => live (x i)
def marked (x : Sample I k d g w l) := tagged fun i => visible (x i)
def present (x : Sample I k d g w l) := tagged fun i => sites (x i)

def wire (x : Sample I k d g w l) (p : I × Fin w) :=
  (cores (x p.1) p.2).image (Prod.mk p.1)

def unfoldAt (a : Pattern I k w) (i : I) : Masks (Fin w) k := fun j => a (i,j)

def readout (x : Sample I k d g w l) (a : Pattern I k w) :=
  tagged fun i => output (x i) (unfoldAt a i)

def layer (I : Type) [Fintype I] [DecidableEq I] (A : Finset (Finset V)) :=
  (copiesOf I A).image tagged

omit [DecidableEq I] in
theorem tagged_inj : Function.Injective (@tagged I V _) := by
  intro a b he
  funext i
  rw [← tagged_rows a i,he,tagged_rows]

theorem layer_tagged {z : I → Finset V} {A : Finset (Finset V)} :
    tagged z ∈ layer I A ↔ ∀ i, z i ∈ A := by
  unfold layer
  simp [tagged_inj.eq_iff]

theorem layer_mem {Z : Finset (I × V)} {A : Finset (Finset V)} :
    Z ∈ layer I A ↔ ∀ i, rows Z i ∈ A := by
  have hh : tagged (rows Z) = Z := by ext ⟨i,v⟩; simp
  exact (congrArg (· ∈ layer I A) hh.symm).to_iff.trans layer_tagged

omit [DecidableEq I] in
theorem measure_nn (x : Sample I k d g w l) : 0 ≤ measure x :=
  prod_nonneg fun _ _ => fee_nn _

theorem coordinate {x : Sample I k d g w l} (hx : x ∈ world I k d g w l) (i : I) :
    x i ∈ modes k d g w l := mem_copiesOf.mp hx i

omit [DecidableEq I] in
@[simp] theorem slots_mem {x : Sample I k d g w l} {i : I} {j : Fin w} :
    (i,j) ∈ slots x ↔ j ∈ live (x i) := by simp [slots]

theorem stack_failure {x : Sample I k d g w l} (hx : x ∈ world I k d g w l) :
    FullFails (slots x) (readout x) (layer I (solutions k d g w l)) := by
  rintro a ⟨i,j⟩ hi he h
  exact local_failure (coordinate hx i) (unfoldAt a i) j (slots_mem.mp hi) he
    (layer_tagged.mp h i)

theorem stack_ok (hk : 0 < k) {x : Sample I k d g w l} (hx : x ∈ world I k d g w l)
    {a : Pattern I k w} (ha : proper a) :
    readout x a ∈ layer I (solutions k d g w l) :=
  layer_tagged.mpr fun i => proper_solution hk (coordinate hx i) (fun j => ha (i,j))

theorem stack_separate {x : Sample I k d g w l} (hx : x ∈ world I k d g w l) :
    (↑(slots x) : Set (I × Fin w)).PairwiseDisjoint (wire x) := by
  rintro ⟨i,j⟩ hij ⟨u,v⟩ huv hn
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨b',hb',he⟩ := mem_image.mp hy'
  cases he
  exact disjoint_left.mp (separated (coordinate hx i) (slots_mem.mp hij) (slots_mem.mp huv)
    (fun he => hn (Prod.ext rfl he))) hb hb'

end
end Robust.Explicit

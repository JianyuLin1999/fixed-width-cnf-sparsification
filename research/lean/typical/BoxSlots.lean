import BoxBump

/-!
# A library of thin random transversals in every direction
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [DecidableEq J] [Fintype J] [Fintype U] [Fintype V]


abbrev Grid (J U : Type) := J → U
abbrev Rect (J U : Type) := J → Finset U

def cells (A : Rect J U) : Finset (Grid J U) := Fintype.piFinset A

omit [Fintype U] in
@[simp] theorem mem_cells {A : Rect J U} {v : Grid J U} :
    v ∈ cells A ↔ ∀ j, v j ∈ A j := Fintype.mem_piFinset

abbrev Site (s m : ℕ) := Fin s × Fin m
abbrev Axis (s b m : ℕ) := Fin s → Fin b → Fin m
abbrev Table (J : Type) (s b m : ℕ) := J → Axis s b m
abbrev Idx (J : Type) (b : ℕ) := J → Fin b

def spoke (A : Axis s b m) (i : Fin b) : Finset (Site s m) :=
  univ.image (fun z => (z,A z i))

def box (A : Table J s b m) (i : Idx J b) : Rect J (Site s m) :=
  fun j => spoke (A j) (i j)

def common (A : Axis s b m) (i h : Fin b) :=
  (univ.filter (fun z => A z i = A z h)).card

@[simp] theorem size_spoke (A : Axis s b m) (i : Fin b) :
    (spoke A i).card = s := by
  rw [spoke,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  simp

theorem common_le (A : Axis s b m) (i h : Fin b) : common A i h ≤ s := by
  simpa [common] using card_le_univ (univ.filter (fun z => A z i = A z h))

theorem size_spoke_inter (A : Axis s b m) (i h : Fin b) :
    (spoke A i ∩ spoke A h).card = common A i h := by
  have he : spoke A i ∩ spoke A h =
      (univ.filter (fun z => A z i = A z h)).image (fun z => (z,A z i)) := by
    ext ⟨z,v⟩
    simp [spoke]
    exact ⟨fun ⟨a,b⟩ => ⟨a.trans b.symm,a⟩,fun ⟨a,b⟩ => ⟨b,a.symm.trans b⟩⟩
  rw [he,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1)]
  rfl

@[simp] theorem size_box (A : Table J s b m) (i : Idx J b) :
    (cells (box A i)).card = s ^ Fintype.card J := by
  rw [cells,Fintype.card_piFinset]
  simp [box]

theorem overlap (A : Table J s b m) (i h : Idx J b) :
    (cells (box A i) ∩ cells (box A h)).card = ∏ j, common (A j) (i j) (h j) := by
  rw [cells,cells,←Fintype.piFinset_inter,Fintype.card_piFinset]
  simp [box,size_spoke_inter]

variable [NeZero m]

def axisLaw (s b m : ℕ) [NeZero m] : Law (Axis s b m) :=
  ((Law.flat (Fin m)).iid (Fin b)).iid (Fin s)

def trial (J : Type) [Fintype J] [DecidableEq J] (s b m : ℕ) [NeZero m] : Law (Table J s b m) :=
  (axisLaw s b m).iid J

theorem common_exp {i j : Fin b} (h : i ≠ j) :
    (axisLaw s b m).E (fun A => exp (L * common A i j)) ≤
      exp ((s:ℝ)*((m:ℝ)⁻¹ * exp L)) := by
  simpa [axisLaw,common] using
    Law.card_exp (I:=Fin s) (L:=L) ((Law.flat (Fin m)).iid (Fin b))
      (fun f => f i = f j) (Law.flat_same h)

theorem common_bump {i j : Fin b} (h : i ≠ j) :
    (axisLaw s b m).E (fun A => bump L (common A i j)) ≤
      (s:ℝ)*(m:ℝ)⁻¹ * exp ((s:ℝ)*((m:ℝ)⁻¹ * exp L)) := by
  simpa [axisLaw,common] using
    Law.bump_exp (I:=Fin s) (L:=L) ((Law.flat (Fin m)).iid (Fin b))
      (fun f => f i = f j) (Law.flat_same h)

end
end Typical.Boxes

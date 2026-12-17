import ExtraPorts

/-!
# Unique-witness projection with an explicit bound on the auxiliary alphabet
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}


def Encodes (P : Assignment I → Prop) (w p q : ℕ) : Prop :=
  ∃ (m : ℕ) (D : CNF (I ⊕ Fin m)), m ≤ q ∧ D.card ≤ p ∧ Width D w ∧ Flagship.Projected.Unique D ∧
    ∀ x, x ∈ Proj D ↔ P x

theorem encode_as [Fintype A] {P : Assignment I → Prop} (D : CNF (I ⊕ A))
    (ha : Fintype.card A ≤ q) (hd : D.card ≤ p) (hw : Width D w)
    (hu : Flagship.Projected.Unique D) (h : ∀ x, x ∈ Proj D ↔ P x) : Encodes P w p q := by
  let e := Fintype.equivFin A
  let f : I ⊕ A → Atom (I ⊕ Fin (Fintype.card A)) := fun v => .inr (Sum.map id e v,true)
  have h' (x : Assignment I) (y : Assignment (Fin (Fintype.card A))) :
      Sat (substCNF D f) (Sum.elim x y) ↔ Sat D (Sum.elim x (y ∘ e)) := by
    rw [subst_sat]
    apply Iff.of_eq
    apply congrArg (Sat D)
    funext i
    cases i <;> simp [f,value]
  refine ⟨_,_,ha,(subst_card D f).trans hd,hw.subst _,?_,?_⟩
  · intro x y z hy hz
    have he := hu x _ _ ((h' x y).mp hy) ((h' x z).mp hz)
    exact e.surjective.injective_comp_right he
  intro x
  rw [← h]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(h' _ _).mp hy⟩
  rintro ⟨y,hy⟩
  exact ⟨y ∘ e.symm,(h' _ _).mpr (by simpa [comp_assoc] using hy)⟩

theorem encode_direct {P : Assignment I → Prop}
    (h : Audit (base variableBit) P w p q) (hw : 3 ≤ w) : Encodes P w (p+4*q) q := by
  obtain ⟨F,D,hF,hD,hW,hU,h⟩ := h.encode hw
  exact encode_as D (by simpa using hF) hD hW hU h

/-- The gate variables and the proposed read bits are both required to be
unique. An incorrect external answer admits no extension. -/
theorem hide_ports [Fintype A] {P : Assignment I → Prop} {W : Assignment (I ⊕ A) → Prop}
    (h : Audit (base variableBit) W w p q) (hw : 3 ≤ w)
    (correct : ∀ (x : Assignment I), P x ↔ ∃ y, W (Sum.elim x y))
    (single : ∀ (x : Assignment I) y z, W (Sum.elim x y) → W (Sum.elim x z) → y = z) :
    Encodes P w (p+4*q) (Fintype.card A + q) := by
  obtain ⟨F,D,hF,hD,hW,hU,h⟩ := h.encode hw
  refine encode_as (shift D) ?_ ((subst_card _ _).trans hD) (hW.subst _) ?_ ?_
  · simpa using Nat.add_le_add_left hF (Fintype.card A)
  · intro i y z hy hz
    rw [shift_sat] at hy hz
    have he := single i (trim y) (trim z) ((h _).mp ⟨_,hy⟩) ((h _).mp ⟨_,hz⟩)
    rw [he] at hy
    have hx := hU _ _ _ hy hz
    funext v
    cases v with
    | inl a => exact congrFun he a
    | inr b => exact congrFun hx b
  intro x
  rw [correct]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨trim y,(h _).mp ⟨_,(shift_sat _ _ _).mp hy⟩⟩
  rintro ⟨y,hy⟩
  obtain ⟨s,hs⟩ := (h _).mpr hy
  exact ⟨Sum.elim y s,(shift_sat _ _ _).mpr hs⟩

end
end Typical.Circuit

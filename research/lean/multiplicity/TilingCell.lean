import OverlapTileWords

/-!
# Fixed and flexible cells with zero, one or two allowed leaf positions
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}

inductive Cell (b : ℕ)
  | point (o : Option (Fin b))
  | arm (a d : Fin b)

def Cell.accepts : Cell b → Option (Fin b) → Prop
  | .point z, y => y = z
  | .arm a d, y => y = none ∨ y = some a ∨ y = some d

def Cell.gain : Cell b → ℕ
  | .point _ => 0
  | .arm _ _ => 1

def pins (u : Fin t) (J : Finset (Fin b)) : CNF (t*b) :=
  J.image fun j => {(pos u j,true)}

def Cell.write (u : Fin t) : Cell b → CNF (t*b)
  | .point none => pins u univ
  | .point (some a) => fixed u a
  | .arm a d => if a = d then pins u (univ.erase a) else free u a d

theorem pins_iff {J : Finset (Fin b)} :
    A ∈ sol (pins u J) ↔ ∀ j ∈ J, A (pos u j) = true := by
  simp [sol,pins]

theorem pins_width (u : Fin t) (J : Finset (Fin b)) : width 2 (pins u J) := by
  intro c hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  simp

theorem Cell.narrow (u : Fin t) (c : Cell b) : width 2 (c.write u) := by
  rcases c with (_|a)|⟨a,d⟩
  · exact pins_width _ _
  · exact tile_width u a a (some a)
  · rw [write]
    split
    · exact pins_width _ _
    exact tile_width u a d none

theorem Cell.budget (u : Fin t) (c : Cell b) :
    (c.write u).card + c.gain ≤ b := by
  rcases c with (_|a)|⟨a,d⟩
  · rw [write,gain,add_zero]
    unfold pins
    exact card_image_le.trans (by simp)
  · rw [write,gain,add_zero]
    unfold fixed
    exact card_image_le.trans (by simp)
  · by_cases h : a = d
    · have ht := Nat.add_le_add_right (show (pins u (univ.erase a)).card ≤
          (univ.erase a).card from card_image_le) 1
      rw [card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin] at ht
      simpa [write,gain,h] using ht
    simpa [write,gain,h,tile] using tile_size u h none

theorem Cell.read_iff (u : Fin t) (c : Cell b) :
    read w ∈ sol (c.write u) ↔ c.accepts (w u) := by
  rcases c with (_|a)|⟨a,d⟩
  · rw [write,pins_iff,accepts]
    cases h : w u with
    | none => simp [h]
    | some a => simp [h]
  · exact fixed_read
  · by_cases h : a = d
    · subst d
      rw [write,if_pos rfl,pins_iff,accepts]
      cases hw : w u with
      | none => simp [hw]
      | some i =>
        simp only [read_pos,hw,mem_erase,mem_univ,and_true,ne_eq,Option.some.injEq,
          reduceCtorEq,false_or,or_self]
        grind
    rw [write,if_neg h,free_read h,accepts]

theorem Cell.sound {c : Cell b} (h : A ∈ sol (c.write u)) (i j : Fin b) (hne : i ≠ j) :
    A (pos u i) = true ∨ A (pos u j) = true := by
  rcases c with (_|a)|⟨a,d⟩
  · exact Or.inl (pins_iff.mp (show A ∈ sol (pins u univ) from h) i (mem_univ _))
  · exact tile_ok (a:=a) (d:=a) (o:=some a) h i j hne
  rw [write] at h
  split at h
  · rw [pins_iff] at h
    by_cases he : i = a
    · exact Or.inr (h j (mem_erase.mpr ⟨by grind,mem_univ _⟩))
    exact Or.inl (h i (mem_erase.mpr ⟨he,mem_univ _⟩))
  exact tile_ok (a:=a) (d:=d) (o:=none) h i j hne

end
end Flagship.Binary.Multiplicity.Boxes

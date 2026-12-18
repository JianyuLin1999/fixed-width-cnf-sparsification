import BistarHall

/-!
# A bipartite star factor from an antitone map and its monotone square
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {F : Fin m → CNF n} {ι : Type}
variable {f : Arrows S L} {Z : Set S}

def Centres (f : Arrows S L) (Z : Set S) :=
  ∀ x : S, x ∈ Z ↔ ∃ y : S, y ∉ Z ∧ f.dest y = x

theorem centres (f : Arrows S L) : ∃ Z, Centres f Z := by
  let F := fun Z : Set S => f.dest '' Zᶜ
  have ha : Antitone F := fun _ _ h => Set.image_mono (compl_le_compl h)
  let R : Set S →o Set S := ⟨F ∘ F,ha.comp ha⟩
  let X := R.lfp
  let Y := F X
  have he : F Y = X := R.map_lfp
  let P := fun x : S => 0 < charge x.val
  have hh {x y : S} (hy : f.dest y = x) : P y ↔ ¬P x := by
    subst x
    exact crossing (f.near y).symm
  let Z : Set S := {x | if P x then x ∈ X else x ∈ Y}
  have hz (x : S) : x ∈ Z ↔ if P x then x ∈ X else x ∈ Y := Iff.rfl
  refine ⟨Z,fun x => ?_⟩
  rw [hz]
  by_cases hx : P x
  · rw [if_pos hx,←he]
    constructor
    · rintro ⟨y,hy,hh'⟩
      exact ⟨y,by simpa [hz,hh hh',hx] using (show y ∉ Y from hy),hh'⟩
    rintro ⟨y,hy,hh'⟩
    exact ⟨y,show y ∉ Y from by simpa [hz,hh hh',hx] using hy,hh'⟩
  rw [if_neg hx]
  constructor
  · rintro ⟨y,hy,hh'⟩
    exact ⟨y,by simpa [hz,hh hh',hx] using (show y ∉ X from hy),hh'⟩
  rintro ⟨y,hy,hh'⟩
  exact ⟨y,show y ∉ X from by simpa [hz,hh hh',hx] using hy,hh'⟩

theorem Centres.receives (h : Centres f Z) {y : S} (hy : y ∉ Z) :
    f.dest y ∈ Z := (h _).mpr ⟨y,hy,rfl⟩

end
end Flagship.Binary.Stars

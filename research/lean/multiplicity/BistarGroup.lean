import BistarCentres

/-!
# Grouping at most two incoming directions in each slot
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

namespace Arrows

def axis (f : Arrows S L) (x : S) : Fin n := Classical.choose (f.near x)
def label (f : Arrows S L) (x : S) := (f.dest x,f.name x)
def senders (f : Arrows S L) (Z : Set S) (r : S × Fin L) :=
  univ.filter fun y => y ∉ Z ∧ f.label y = r
def group (f : Arrows S L) (Z : Set S) (r : S × Fin L) :=
  (f.senders Z r).image f.axis

theorem reverse_axis (f : Arrows S L) (x : S) : toggle (f.dest x).val (f.axis x) = x.val := by
  have he : toggle x.val (f.axis x) = (f.dest x).val := Classical.choose_spec (f.near x)
  rw [←he,toggle_toggle]

theorem sends {x : S} {r : S × Fin L} :
    x ∈ f.senders Z r ↔ x ∉ Z ∧ f.label x = r := by simp [senders]

theorem two_senders (f : Arrows S L) (Z : Set S) (r : S × Fin L) :
    (f.senders Z r).card ≤ 2 := by
  suffices hh : (f.senders Z r).card ≤ (univ : Finset Bool).card by simpa using hh
  apply card_le_card_of_injOn f.bit (fun _ _ => mem_univ _)
  intro x hx y hy he
  have hh := (sends.mp hx).2.trans (sends.mp hy).2.symm
  rw [label,label,Prod.mk.injEq] at hh
  exact f.unique (by simp [he,hh])

def Active (f : Arrows S L) (Z : Set S) (r : S × Fin L) := (f.senders Z r).Nonempty

abbrev Label (f : Arrows S L) (Z : Set S) := {r // f.Active Z r}

theorem small (r : f.Label Z) : Tiny (f.group Z r.val) :=
  ⟨r.property.image _,card_image_le.trans (f.two_senders ..)⟩

theorem member (r : f.Label Z) {A : Assignment n} :
    A ∈ star r.val.1.val (f.group Z r.val) ↔
      A = r.val.1.val ∨ ∃ y ∈ f.senders Z r.val, y.val = A := by
  rw [in_star]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    have he : f.dest y = r.val.1 := congrArg Prod.fst (sends.mp hy).2
    exact ⟨y,hy,by rw [←he,reverse_axis]⟩
  rintro ⟨y,hy,rfl⟩
  have he : f.dest y = r.val.1 := congrArg Prod.fst (sends.mp hy).2
  exact ⟨_,mem_image_of_mem _ hy,by rw [←he,reverse_axis]⟩

theorem target (h : Centres f Z) (r : f.Label Z) : r.val.1 ∈ Z := by
  obtain ⟨y,hy⟩ := r.property
  obtain ⟨hy,he⟩ := sends.mp hy
  rw [←he]
  exact h.receives hy
end Arrows

end
end Flagship.Binary.Stars

import BistarGroup

/-!
# Labelled stars cover exactly the given set with the prescribed pointwise bound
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

theorem alone (hD : Tiny D) : Shape univ 1 {D} := by
  exact ⟨card_singleton _,fun _ _ => subset_univ _,fun _ he =>
    (mem_singleton.mp he).symm ▸ hD,by simp⟩

namespace Arrows
def piece (r : f.Label Z) : CNF n := formula r.val.1.val {f.group Z r.val}

theorem atomic (r : f.Label Z) : Atomic 1 (piece r) :=
  ⟨_,_,alone (small r),rfl⟩

theorem test (r : f.Label Z) : A ∈ sol (piece r) ↔
    A = r.val.1.val ∨ ∃ y ∈ f.senders Z r.val, y.val = A := by
  rw [←model,piece,formula_test (alone (small r)),single_star]
  exact member r

theorem name_of_hit {r : f.Label Z} (h : Centres f Z) {x : S}
    (hx : x.val ∈ sol (piece r)) : r.val.1 = if x ∈ Z then x else f.dest x := by
  rcases (test r).mp hx with he|⟨y,hy,he⟩
  · have hh : x = r.val.1 := Subtype.ext he
    rw [hh,if_pos (target h r)]
  obtain rfl : y = x := Subtype.ext he
  obtain ⟨hy,he⟩ := sends.mp hy
  rw [if_neg hy,←he]
  rfl

theorem safe {r : f.Label Z} (ha : A ∈ sol (piece r)) : A ∈ S := by
  rcases (test r).mp ha with rfl|⟨y,_,rfl⟩
  · exact r.val.1.property
  exact y.property

theorem assigned (f : Arrows S L) {x : S} (hx : x ∉ Z) :
    ∃ r : f.Label Z, x.val ∈ sol (piece r) ∧ r.val.1 = f.dest x := by
  have hh : x ∈ f.senders Z (f.label x) := sends.mpr ⟨hx,rfl⟩
  let r : f.Label Z := ⟨_,x,hh⟩
  exact ⟨r,(test r).mpr (Or.inr ⟨x,hh,rfl⟩),rfl⟩

theorem complete (h : Centres f Z) (x : S) : ∃ r : f.Label Z, x.val ∈ sol (piece r) := by
  by_cases hx : x ∈ Z
  · obtain ⟨y,hy,rfl⟩ := (h x).mp hx
    obtain ⟨r,_,hr⟩ := assigned f hy
    exact ⟨r,(test r).mpr (Or.inl (by rw [hr]))⟩
  obtain ⟨r,hr,_⟩ := assigned f hx
  exact ⟨_,hr⟩

theorem budget (h : Centres f Z) (A : Assignment n) :
    ∑ r : f.Label Z, Hit (piece r) A ≤ L := by
  rw [show (∑ r : f.Label Z, Hit (piece r) A) =
      (univ.filter fun r : f.Label Z => A ∈ sol (piece r)).card by simp [Hit]]
  have he : (univ : Finset (Fin L)).card = L := by simp
  refine le_trans ?_ he.le
  apply card_le_card_of_injOn (fun r => r.val.2) (fun _ _ => mem_univ _)
  intro r hr t ht he
  obtain ⟨_,hr⟩ := mem_filter.mp hr
  obtain ⟨_,ht⟩ := mem_filter.mp ht
  let x : S := ⟨_,safe hr⟩
  exact Subtype.ext (Prod.ext ((name_of_hit (x:=x) h hr).trans
    (name_of_hit (x:=x) h ht).symm) he)
end Arrows

end
end Flagship.Binary.Stars

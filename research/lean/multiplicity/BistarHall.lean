import BistarNeighbour

/-!
# Hall matching with two slots per permitted copy of a point
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {F : Fin m → CNF n} {ι : Type}

theorem opposite (h : Near A B) : charge B = -charge A := by
  obtain ⟨i,rfl⟩ := h
  exact negate _ _

theorem magnitude (A : Assignment n) : |charge A| = 1 := by
  rw [charge,Finset.abs_prod]
  exact prod_eq_one (fun i _ => by unfold value; split <;> simp)

theorem crossing (h : Near A B) : 0 < charge B ↔ ¬0 < charge A := by
  rw [opposite h]
  have ht := magnitude A
  rcases le_total 0 (charge A) with he|he
  · rw [abs_of_nonneg he] at ht
    simp [ht]
  rw [abs_of_nonpos he] at ht
  constructor <;> intro <;> linarith

structure Arrows (S : Finset (Assignment n)) (L : ℕ) where
  dest : S → S
  name : S → Fin L
  bit : S → Bool
  near : ∀ x : S, Near x.val (dest x).val
  unique : Injective (fun x => (dest x,name x,bit x))

def slots (S : Finset (Assignment n)) (L : ℕ) (x : S) :=
  (S.filter (Near x)) ×ˢ (univ : Finset (Fin L × Bool))

theorem free_slots (h : Expands S L) (R : Finset S) :
    R.card ≤ (R.biUnion (slots S L)).card := by
  let T := R.image (fun x : S => x.val)
  have ht : T ⊆ S := by
    intro A ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact x.property
  have he : T.card = R.card := card_image_of_injective _ Subtype.val_injective
  have hu : R.biUnion (slots S L) = (neigh S T) ×ˢ (univ : Finset (Fin L × Bool)) := by
    ext p
    simp only [mem_biUnion,slots,mem_product,mem_filter,mem_univ,and_true,neighbour]
    constructor
    · rintro ⟨x,hx,hp,hn⟩
      exact ⟨hp,x,mem_image.mpr ⟨_,hx,rfl⟩,hn⟩
    rintro ⟨hp,A,hA,hn⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact ⟨x,hx,hp,hn⟩
  rw [hu,←he,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact (h T ht).trans_eq (by ring)

theorem arrows (h : Expands S L) : Nonempty (Arrows S L) := by
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp (free_slots h)
  have hd (x : S) := mem_filter.mp (mem_product.mp (hm x)).1
  refine ⟨⟨fun x => ⟨(f x).1,(hd x).1⟩,fun x => (f x).2.1,fun x => (f x).2.2,
    fun x => (hd x).2,?_⟩⟩
  intro x y he
  exact hf (congrArg (fun z : S × Fin L × Bool => (z.1.val,z.2)) he)

end
end Flagship.Binary.Stars

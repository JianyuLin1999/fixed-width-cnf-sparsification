import SampleSelect

/-!
# Only positive-dimensional shadows are sampled
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def upperFaces (F : Finset (Point n)) := F.filter fun E => 2 ≤ E.card
def atoms (F : Finset (Point n)) := F.filter fun E => E.card = 1

theorem faces_sub (F : Finset (Point n)) : upperFaces F ⊆ F := filter_subset _ _

theorem face_rank (hf : Ranked h F) {z : Token n} (hz : z ∈ tokens (upperFaces F)) :
    0 < z.1.card ∧ z.1.card+1 ≤ h := by
  obtain ⟨hn,hm⟩ := mem_token.mp hz
  obtain ⟨he,hv⟩ := mem_filter.mp hm
  have hh := (hf _ he).2
  rw [card_insert_of_notMem hn] at hv hh
  omega

theorem touching_split (hf : Ranked h F) (C : Point n) :
    (touching F C).card ≤ (touching (upperFaces F) C).card + (atoms F).card := by
  have he : F = upperFaces F ∪ atoms F := by
    ext E
    simp only [mem_union,atoms,upperFaces,mem_filter]
    exact ⟨fun h => by have := (hf _ h).1; by_cases hm : E.card = 1; exact Or.inr ⟨h,hm⟩; exact Or.inl ⟨h,by omega⟩,fun h => h.elim And.left And.left⟩
  have ht : Uniform (atoms F) 1 := fun _ h => (mem_filter.mp h).2
  calc
    _ = (touching (upperFaces F ∪ atoms F) C).card := by rw [← he]
    _ ≤ _ := (touching_union _ _ _).trans (Nat.add_le_add_left ((card_filter_le _ _).trans
      ((token_count ht).trans (by simp))) _)

theorem atoms_small (hq : 0 < q) (hm : mass q F ≤ q*b) : ((atoms F).card:ℝ) ≤ b := by
  apply le_of_mul_le_mul_left _ hq
  have h := (mass_mono hq.le (show atoms F ⊆ F from filter_subset _ _)).trans hm
  rw [mass,sum_congr rfl (g:=fun _ => q) (fun E he => by rw [(mem_filter.mp he).2,pow_one]),
    sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

theorem add_atoms (hf : Ranked h F) (hq : 0 < q) (hm : mass q F ≤ q*b) (X : Point n)
    (hh : protectedBy (upperFaces F) G b X) : protectedBy F G (2*b) X := by
  intro C hc he
  refine (Nat.cast_le.mpr (touching_split hf C)).trans ?_
  rw [Nat.cast_add,two_mul]
  exact add_le_add (hh C hc he) (atoms_small hq hm)

theorem marked_pair (F : Finset (Point n)) (C : Point n) :
    (marked (tokens F ×ˢ tokens F) doubleFace C).card = (touching F C).card^2 := by
  have he : marked (tokens F ×ˢ tokens F) doubleFace C = touching F C ×ˢ touching F C := by
    ext ⟨z,w⟩
    simp only [marked,touching,doubleFace,mem_filter,mem_product,union_subset_iff]
    tauto
  rw [he,card_product,sq]

theorem double_shaded (hb : 0 < b) {X : Point n}
    (hs : shaded (tokens F ×ˢ tokens F) doubleFace G (b^2) X) :
    protectedBy F G b X := by
  intro C hc he
  have hh := hs C hc he
  rw [marked_pair,Nat.cast_pow] at hh
  nlinarith

end
end Typical.Survival

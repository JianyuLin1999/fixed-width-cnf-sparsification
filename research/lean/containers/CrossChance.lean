import MatchingSide

/-!
# Independence on the product of two matchings
-/
namespace Flagship.Containers.Test
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} {r d i j k m n : ℕ} {a b p u x η : ℝ}

variable {I J : Type*} [DecidableEq V] {s : Finset I} {t : Finset J} {f : I → Finset V} {g : J → Finset V} {A X Y E : Finset V}


def cross (s : Finset I) (f : I → Finset V) (t : Finset J) (g : J → Finset V) : Graph V :=
  (s ×ˢ t).image (fun x => f x.1 ∪ g x.2)

theorem either : Legal (cross s f t g) X ↔ avoids s f X ∨ avoids t g X := by
  constructor
  · intro h
    by_cases ha : avoids s f X
    · exact Or.inl ha
    right
    unfold avoids at ha
    push Not at ha
    obtain ⟨i,hi,hf⟩ := ha
    intro j hj hg
    exact h _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩) (union_subset hf hg)
  rintro h E he hs
  obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp he
  obtain ⟨hi,hj⟩ := mem_product.mp hh
  exact h.elim (fun ha => ha i hi (subset_union_left.trans hs))
    (fun ha => ha j hj (subset_union_right.trans hs))

theorem cut (hd : Disjoint (s.biUnion f) Y) :
    avoids s f (X ∪ Y ∪ A) ↔ avoids s f (X ∪ A) := by
  have ht (i) (hi : i ∈ s) : f i ⊆ X ∪ Y ∪ A ↔ f i ⊆ X ∪ A :=
    cut_left (hd.mono_left fun _ hv => mem_biUnion.mpr ⟨_,hi,hv⟩)
  exact ⟨fun h i hi hs => h i hi ((ht _ hi).mpr hs),fun h i hi hs => h i hi ((ht _ hi).mp hs)⟩

def join (x y : ℝ) := 1-(1-x)*(1-y)

theorem cross_chance [Fintype V] (p : ℝ) (A : Finset V)
    (hf : (↑s : Set I).PairwiseDisjoint f) (hg : (↑t : Set J).PairwiseDisjoint g)
    (hd : Disjoint (s.biUnion f) (t.biUnion g))
    (hu : s.biUnion f ∪ t.biUnion g = univ) :
    chance p (cross s f t g) A = join (side p s f A) (side p t g A) := by
  have ht : (1 : ℝ) - chance p (cross s f t g) A =
      (1-side p s f A)*(1-side p t g A) := by
    rw [chance,← hu,← matching p A hf,← matching p A hg]
    have eq (S : Finset V) (h : Finset V → ℝ) :
        1-prodAvg p S h = prodAvg p S (fun Y => 1-h Y) := by
      rw [sub p S (fun _ => 1) h,const]
    rw [eq,eq,eq]
    refine factor p hd _ _ _ ?_
    intro X hx Y hy
    rw [either,cut (hd.mono_right hy),union_comm X Y,cut (hd.symm.mono_right hx)]
    by_cases h : avoids s f (X ∪ A) <;> simp [h]
  rw [join,← ht]
  ring

end
end Flagship.Containers.Test

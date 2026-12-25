import MixGlobal

/-!
# Rank-bounded constraints from missed coordinates of words
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

abbrev Word (r m : ℕ) := Fin m → Fin r

variable [NeZero r]
variable {E X : Finset (Word r m)}

def missing (E : Finset (Word r m)) :=
  univ.filter (fun j => ∀ w ∈ E, w j ≠ 0)

def family (r m k : ℕ) [NeZero r] : Graph (Word r m) :=
  (univ : Finset (Finset (Word r m))).filter
    fun E => E.Nonempty ∧ E.card ≤ r ∧ (missing E).card ≤ k

theorem mem_family : E ∈ family r m k ↔ E.Nonempty ∧ E.card ≤ r ∧ (missing E).card ≤ k :=
  mem_filter.trans (and_iff_right (mem_univ _))

def rotate (i : Fin r) : Equiv.Perm (Word r m) := Equiv.addRight (fun _ => i)

theorem rotate_zero (z : Word r m) (j : Fin m) : rotate (-z j) z j = 0 := by
  change z j + (-z j) = 0
  exact add_neg_cancel _

theorem covered (z : Word r m) (f : Fin r → Word r m) :
    (missing (univ.image f)).card ≤ ∑ i, hammingDist (rotate i z) (f i) := by
  let D (i : Fin r) := univ.filter (fun j => rotate i z j ≠ f i j)
  have hs : missing (univ.image f) ⊆ univ.biUnion D := by
    intro j hj
    let i := -z j
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have he : rotate i z j = 0 := rotate_zero _ _
    rw [he]
    exact Ne.symm ((mem_filter.mp hj).2 (f i) (mem_image_of_mem f (mem_univ _)))
  exact (card_le_card hs).trans card_biUnion_le

theorem transport (hh : free (family r m k) X)
    (z : Word r m) (f : Fin r → Word r m) (hf : ∀ i, f i ∈ X) :
    k < ∑ i, hammingDist (rotate i z) (f i) := by
  by_contra! hm
  have hs : univ.image f ⊆ X := image_subset_iff.mpr (fun i _ => hf i)
  exact hh (univ.image f) (mem_family.mpr ⟨univ_nonempty.image _,
    card_image_le.trans (by simp),(covered z f).trans hm⟩) hs

end
end Flagship.Containers.Routing.Rounding.Mixture

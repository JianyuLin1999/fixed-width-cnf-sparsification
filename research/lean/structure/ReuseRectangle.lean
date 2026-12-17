import ReuseMaps

/-!
# Counting the pairs exposed by a read-once tree
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

/-- In the target graph, distinct vertices have at most one common neighbour. -/
def Thin (N : Graph R) : Prop :=
  (∀ x, ({x} : Finset R) ∉ N) ∧
  ∀ x y z w, x ≠ y → ({x,z} : Finset R) ∈ N → ({x,w} : Finset R) ∈ N →
    ({y,z} : Finset R) ∈ N → ({y,w} : Finset R) ∈ N → z = w

def matrix (A B : Finset R) : Graph R :=
  (A ×ˢ B).image (fun e => ({e.1,e.2} : Finset R))

theorem matrix_of {A B : Finset R} {x y : R} (hx : x ∈ A) (hy : y ∈ B) :
    ({x,y} : Finset R) ∈ matrix A B :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem Thin.width (h : Thin N) (A B : Finset R)
    (h' : ∀ x ∈ A, ∀ y ∈ B, ({x,y} : Finset R) ∈ N)
    (hm : (matrix A B).Nonempty) : (matrix A B).card < A.card + B.card := by
  have hp : (matrix A B).card ≤ A.card * B.card := card_image_le.trans_eq (card_product _ _)
  have hn := card_pos.mpr hm
  by_cases hx : A.card ≤ 1
  · have h₁ : A.card = 1 := by
      by_contra hh
      rw [show A.card = 0 by omega,zero_mul] at hp
      omega
    rw [h₁,one_mul] at hp
    omega
  have hy : B.card ≤ 1 := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (lt_of_not_ge hx)
    exact card_le_one.mpr fun z hz w hw =>
      h.2 x y z w hxy (h' x hx z hz) (h' x hx w hw) (h' y hy z hz) (h' y hy w hw)
  have h₁ : B.card = 1 := by
    by_contra hh
    rw [show B.card = 0 by omega,mul_zero] at hp
    omega
  rw [h₁,mul_one] at hp
  omega

def Marks (π : V → R) (C S : Finset V) (P : Finset V → Prop) (N : Graph R) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ¬P (insert u (insert v S)) → ({π u,π v} : Finset R) ∈ N

def Bound (π : V → R) (C S U : Finset V) (P : Finset V → Prop) : Prop :=
  ∃ G : Graph R, Marks π C S P G ∧ (G.Nonempty → G.card < (U ∩ C).card)

theorem Bound.up (h : Bound π C S U P) (hu : U ⊆ T)
    (he : ∀ u ∈ C, ∀ v ∈ C, ¬Q (insert u (insert v S)) → ¬P (insert u (insert v S))) :
    Bound π C S T Q := by
  obtain ⟨G,hg,hc⟩ := h
  exact ⟨G,fun u hu v hv hh => hg u hu v hv (he u hu v hv hh),
    fun hn => (hc hn).trans_le (card_le_card (inter_subset_inter hu Subset.rfl))⟩

theorem size_add (hd : Disjoint U T) (C : Finset V) :
    ((U ∪ T) ∩ C).card = (U ∩ C).card + (T ∩ C).card := by
  rw [union_inter_distrib_right,card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]

theorem Bound.sum (h : Bound π C S U P) (h' : Bound π C S T Q) (hd : Disjoint U T) :
    Bound π C S (U ∪ T) (fun X => P X ∧ Q X) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := h'
  refine ⟨A ∪ B,?_,?_⟩
  · intro u hu v hv hh
    by_cases hp : P (insert u (insert v S))
    · exact mem_union_right _ (hb u hu v hv (fun hq => hh ⟨hp,hq⟩))
    exact mem_union_left _ (ha u hu v hv hp)
  · intro hn
    rw [size_add hd]
    have ha' : A.card ≤ (U ∩ C).card := by
      by_contra! h
      exact (not_lt_of_ge h.le) (hA (card_pos.mp (by omega)))
    have hb' : B.card ≤ (T ∩ C).card := by
      by_contra! h
      exact (not_lt_of_ge h.le) (hB (card_pos.mp (by omega)))
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    rcases union_nonempty.mp hn with h|h
    · exact Nat.add_lt_add_of_lt_of_le (hA h) hb'
    exact Nat.add_lt_add_of_le_of_lt ha' (hB h)

end
end Flagship.Containers.Routing.Reused.Hierarchy

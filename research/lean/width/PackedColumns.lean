import ColumnCells

/-!
# The exact projection theorem for a finite family of signed clauses

Set u to the number of rows in a group and p to the maximum pattern
length. The clause budget includes all pattern definitions.
-/
namespace Flagship.Grouping
open Finset Projected
open scoped Classical
noncomputable section
variable {X : Type} {p u k : ℕ} {A F : CNF X}

theorem pack (L : Layout A F k) (hp : 0 < p) :
    ∃ K : Links X, Ledger (library A p) k F K ∧
      p*K.card ≤ F.card + L.cells.card*(p-1) := by
  choose W hW using fun a => split_rows hp (L.rows a)
  let f := fun a : Clause X × Clause X => (W a).image fun s => (s,a.2)
  let K := L.cells.biUnion f
  refine ⟨K,⟨?_,?_,?_⟩,?_⟩
  · intro q hq
    obtain ⟨a,ha,hq⟩ := mem_biUnion.mp hq
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hq
    obtain ⟨ht,hc⟩ := (hW a).fits S hs
    exact mem_biUnion.mpr ⟨a.1,(L.shape ha).1,mem_small.mpr ⟨ht.trans (L.rows_fit a),hc⟩⟩
  · intro q hq
    obtain ⟨a,ha,hq⟩ := mem_biUnion.mp hq
    obtain ⟨S,_,rfl⟩ := mem_image.mp hq
    exact (L.shape ha).2
  · intro x
    rw [L.row_property]
    constructor
    · intro h q hq
      obtain ⟨a,ha,hq⟩ := mem_biUnion.mp hq
      obtain ⟨S,hs,rfl⟩ := mem_image.mp hq
      by_cases ht : holds x a.2
      · exact Or.inr ht
      exact Or.inl (fun l hl => (h a ha l (((hW a).fits S hs).1 hl)).resolve_right ht)
    intro h a ha l hl
    obtain ⟨S,hs,hh⟩ := (hW a).spans l hl
    exact (h (S,a.2) (mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hs⟩)).imp_left (fun h => h l hh)
  have hsize (a) (_ : a ∈ L.cells) : p*(f a).card ≤ (L.rows a).card+(p-1) :=
    (Nat.mul_le_mul_left _ card_image_le).trans (hW a).size
  apply (Nat.mul_le_mul_left _ (card_biUnion_le (s:=L.cells) (t:=f))).trans
  rw [mul_sum]
  apply (sum_le_sum hsize).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add_right L.rows_sum _

def groups (n u : ℕ) := (n*2+(u-1))/u
def helpers (n u p : ℕ) := groups n u * B u p
def uses (n m k u p : ℕ) := (m+groups n u*B (n*2) (k-1)*(p-1))/p
def amount (n m k u p : ℕ) := 3*helpers n u p + uses n m k u p

def Realizes (F : CNF X) (k a m : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (G : CNF (X ⊕ Y)),
    Fintype.card Y ≤ a ∧ G.card ≤ m ∧ Width G k ∧
    Proj G = {x | Sat F x} ∧ (3 ≤ k → Projected.Unique G)

theorem compile [Fintype X] [Nonempty X] (hw : Width F k) (hk : 2 ≤ k)
    (hu : 0 < u) (hp : 0 < p) (hne : ∅ ∉ F) :
    Realizes F k (helpers (Fintype.card X) u p) (amount (Fintype.card X) F.card k u p) := by
  obtain ⟨A,hA⟩ := split_rows hu (univ : Finset (Lit X))
  obtain ⟨L⟩ := layout_exists hA hw hne
  obtain ⟨K,hK,hs⟩ := pack L hp
  let G := library A p
  have ha : A.card ≤ groups (Fintype.card X) u := by
    simpa [groups,Lit] using chunks_card hA hu
  have hg : G.words.card ≤ helpers (Fintype.card X) u p :=
    (library_count A (fun C hc => (hA.fits C hc).2) p).trans (Nat.mul_le_mul_right _ ha)
  have hq : K.card ≤ uses (Fintype.card X) F.card k u p := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm]
    exact hs.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (L.size.trans (Nat.mul_le_mul_right _ ha))) _)
  refine ⟨G.Key,inferInstance,G.output k K,?_,?_,hK.width hk,hK.projects,
    fun h => G.output_unique h K⟩
  · simpa [Library.Key] using hg
  exact (G.output_count _ _).trans (Nat.add_le_add (Nat.mul_le_mul_left _ hg) hq)

end
end Flagship.Grouping

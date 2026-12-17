import OrderMean

/-!
# From bijections on the pair set to all initial segments
-/
namespace Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
open Finset Function Filter OrderLaw
open scoped Classical Topology
noncomputable section
variable {V : Type*} [DecidableEq V] {W A : Finset V} {P : Finset (Finset V)}
variable {n m k i j h Δ : ℕ} {p q ρ ε : ℝ}

/-- An explicit order, listing all elements exactly once. -/
abbrev Listing (W : Finset V) := Fin W.card ≃ ↥W

def prefixOf (e : Listing W) (m : ℕ) :=
  (univ.filter fun i : Fin W.card => i.val < m).image fun i => (e i).val

def chainTo (e : Listing W) (m : ℕ) := (range (m+1)).image (prefixOf e)
def chain (e : Listing W) := chainTo e W.card

theorem inPrefix (e : Listing W) (v : V) :
    v ∈ prefixOf e m ↔ ∃ i : Fin W.card, i.val < m ∧ (e i).val = v := by
  simp [prefixOf]

theorem emptyPrefix (e : Listing W) : prefixOf e 0 = ∅ := by
  ext v; simp [inPrefix]

theorem fullPrefix (e : Listing W) : prefixOf e W.card = W := by
  ext v;rw [inPrefix]
  constructor
  · rintro ⟨i,_,rfl⟩;exact (e i).property
  · intro hv
    exact ⟨e.symm ⟨v,hv⟩,Fin.isLt _,by rw [e.apply_symm_apply]⟩

theorem next (e : Listing W) (hm : m < W.card) :
    prefixOf e (m+1) = insert (e ⟨m,hm⟩).val (prefixOf e m) ∧
    (e ⟨m,hm⟩).val ∉ prefixOf e m := by
  constructor
  · ext v
    rw [inPrefix,mem_insert,inPrefix]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i.val=m
      · left;rw [show i=(⟨m,hm⟩:Fin W.card) from Fin.ext h]
      · exact .inr ⟨i,by omega,rfl⟩
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨⟨m,hm⟩,Nat.lt_succ_self _,rfl⟩
      · exact ⟨i,by omega,rfl⟩
  · intro hv
    obtain ⟨i,hi,he⟩ := (inPrefix _ _).mp hv
    have hh := e.injective (Subtype.ext he)
    rw [hh] at hi
    exact lt_irrefl _ hi

theorem lengths (e : Listing W) (hm : m ≤ W.card) : (prefixOf e m).card = m := by
  induction m with
  | zero => rw [emptyPrefix,card_empty]
  | succ m ih =>
    obtain ⟨he,hv⟩ := next e (show m < W.card from hm)
    rw [he,card_insert_of_notMem hv,ih (by omega)]

theorem partialRun (e : Listing W) (hm : m ≤ W.card) :
    Run (prefixOf e m) (chainTo e m) := by
  induction m with
  | zero =>
    rw [emptyPrefix,chainTo,zero_add,range_one,image_singleton,emptyPrefix]
    exact .empty
  | succ m ih =>
    obtain ⟨he,hv⟩ := next e (show m < W.card from hm)
    rw [chainTo,range_add_one,image_insert,he]
    exact (ih (by omega)).grow hv

theorem valid (e : Listing W) : chain e ∈ paths W := by
  have h := partialRun e le_rfl
  rw [fullPrefix] at h
  exact belongs.mpr h

end
end Flagship.Containers.Routing.Universality.Pivot.EdgeOrders

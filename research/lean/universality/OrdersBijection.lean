import OrdersPrefix

/-!
# Recovering each ordering uniquely from its complete chain
-/
namespace Flagship.Containers.Routing.Universality.Pivot.EdgeOrders
open Finset Function Filter OrderLaw
open scoped Classical Topology
noncomputable section
variable {V : Type*} [DecidableEq V] {W A : Finset V} {P : Finset (Finset V)}
variable {n m k i j h Δ : ℕ} {p q ρ ε : ℝ}

theorem belongs_chain {S : Finset V} (e : Listing W) :
    S ∈ chain e ↔ ∃ m ≤ W.card, prefixOf e m = S := by
  simp only [chain,chainTo,mem_image,mem_range,Nat.lt_succ_iff]

theorem unique_prefix {e e' : Listing W} (he : chain e = chain e') (hm : m ≤ W.card) :
    prefixOf e m = prefixOf e' m := by
  have hx := (belongs_chain e (S:=prefixOf e m)).mpr ⟨m,hm,rfl⟩
  rw [he,belongs_chain] at hx
  obtain ⟨k,hk,h⟩ := hx
  have hc := congrArg card h
  rw [lengths e hm,lengths e' hk] at hc
  exact hc ▸ h.symm

theorem distinct (W : Finset V) : Injective (chain (W:=W)) := by
  intro e e' h
  ext i
  obtain ⟨he,hv⟩ := next e i.isLt
  have hh := mem_insert_self (e i).val (prefixOf e i.val)
  rw [←he,unique_prefix h i.isLt,(next e' i.isLt).1] at hh
  refine (mem_insert.mp hh).resolve_right ?_
  rw [← unique_prefix h i.isLt.le]
  exact hv

theorem from_run (hp : Run W P) : ∃ e : Listing W, chain e = P := by
  let e := W.equivFin.symm
  obtain ⟨σ,hσ,hs⟩ := (belongs.mp (valid e)).transitive hp
  have ht : ∀ v : V, v ∈ W ↔ σ v ∈ W := by
    intro v
    conv_rhs => rw [←hσ.image_eq]
    simp
  let g : Listing W := e.trans (σ.subtypeEquiv ht)
  refine ⟨g,?_⟩
  rw [←hs,OrderLaw.send,chain,chainTo,chain,chainTo,image_image]
  apply image_congr
  intro i _
  rw [Function.comp_apply,prefixOf,prefixOf,image_image]
  rfl

theorem all_orders (W : Finset V) :
    univ.image (chain (W:=W)) = paths W := by
  ext P; rw [mem_image]
  constructor
  · rintro ⟨e,_,rfl⟩;exact valid e
  · intro h
    obtain ⟨e,he⟩ := from_run (belongs.mp h)
    exact ⟨e,mem_univ _,he⟩

end
end Flagship.Containers.Routing.Universality.Pivot.EdgeOrders

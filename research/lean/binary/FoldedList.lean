import FoldedLocator
import FoldedFibres

/-!
# A list bound for disjoint windows of a folded Reed–Solomon word
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

/-- A specialization of the folded-code interpolation argument of
Guruswami, Umans and Vadhan. We only need a small-neighborhood list bound. -/
theorem Frame.short_list (ha : Frame γ K L) (hu : u+K*(u*d) < L)
    (hp : u < p-1) (hd : d < p-1) (T : Finset (Vec p (K+1))) (ht : T.card < u^(K+1)) :
    (univ.filter (fun f : Vec p d => symbols γ K L f ⊆ T)).card ≤ p^K := by
  let E := AlgebraicClosure (ZMod p)
  have hpp : 0 < p-1 := by omega
  obtain ⟨β,hg⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (ZMod p) E γ) hpp
  obtain ⟨Q,R,hne,he⟩ := interpolate T ht
  let A := univ.filter (fun f : Vec p d => symbols γ K L f ⊆ T)
  let F := locator β Q - locator β R
  have hn : F ≠ 0 := sub_ne_zero.mpr (fun h => hne (locator_inj ha.prim hg hp h))
  have hv : F.natDegree ≤ p^K :=
    (natDegree_sub_le _ _).trans ((max_le (locator_degree Q (by omega))
      (locator_degree R (by omega))).trans (by omega))
  by_contra! h
  apply hn
  let f := fun x : A => value β x.val
  have hin : Injective f := (orbit_injective ha.prim hg hd).comp Subtype.val_injective
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hin ?_ ?_
  · intro x
    rw [show F = locator β Q - locator β R from rfl,eval_sub,sub_eq_zero]
    unfold f
    rw [←fold_to_root hg,←fold_to_root hg,ha.polynomial hu he (mem_filter.mp x.property).2]
  rw [Fintype.card_coe]
  exact hv.trans_lt h

end
end Flagship.Folded

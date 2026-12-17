import FoldedSymbols
import FoldedRadix

/-!
# A finite interpolation step for folded Reed–Solomon symbols
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

abbrev Table (p K u : ℕ) := Digits K u → Vec p u

def query (Q : Table p K u) (z : Vec p (K+1)) :=
  ∑ e, (form (Q e)).eval (z 0) * ∏ j : Fin K, z j.succ ^ (e j).val

theorem interpolate (T : Finset (Vec p (K+1))) (ht : T.card < u^(K+1)) :
    ∃ Q R : Table p K u, Q ≠ R ∧ ∀ z ∈ T, query Q z = query R z := by
  let read := fun Q : Table p K u => fun z : T => query Q z.val
  have hc : Fintype.card (T → ZMod p) < Fintype.card (Table p K u) := by
    unfold Table Digits
    rw [Fintype.card_fun,Fintype.card_coe,ZMod.card,Fintype.card_fun,vec_card,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,←pow_succ']
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt ht
  obtain ⟨Q,R,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt read hc
  exact ⟨Q,R,hne,fun z hz => congrFun he ⟨z,hz⟩⟩

def pull (γ : ZMod p) (Q : Table p K u) (f : Vec p d) : (ZMod p)[X] :=
  ∑ e, form (Q e) * ∏ j : Fin K, ((form f).comp (C (γ^j.val)*X)) ^ (e j).val

theorem pull_eval (γ : ZMod p) (Q : Table p K u) (f : Vec p d) (i : Fin L) :
    (pull γ Q f).eval (seed γ K i) = query Q (symbol γ K f i) := by
  simp only [pull,query,eval_finsetSum,eval_mul,eval_prod,eval_pow,eval_comp,
    eval_C,eval_X,symbol,Fin.cons_zero,Fin.cons_succ,slot]

theorem pull_degree (γ : ZMod p) (Q : Table p K u) (f : Vec p d) :
    (pull γ Q f).natDegree ≤ u+K*(u*d) := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro e _
  refine natDegree_mul_le.trans (Nat.add_le_add ((form_degree _).trans (by omega)) ?_)
  refine (natDegree_prod_le _ _).trans ?_
  apply le_trans (sum_le_card_nsmul _ _ (u*d) ?_)
  · simp
  intro j _
  apply natDegree_pow_le.trans
  refine Nat.mul_le_mul (e j).isLt.le (natDegree_comp_le.trans ?_)
  refine (Nat.mul_le_mul ((form_degree f).trans (b := d-1) (c:=d) (by omega))
    ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans ?_
  rw [mul_one]

theorem Frame.polynomial {T : Finset (Vec p (K+1))} {Q R : Table p K u} {f : Vec p d}
    (ha : Frame γ K L) (hu : u+K*(u*d) < L)
    (he : ∀ z ∈ T, query Q z = query R z) (hf : symbols γ K L f ⊆ T) :
    pull γ Q f = pull γ R f := by
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ha.seed_inj ?_ ?_
  · intro i
    rw [eval_sub,pull_eval,pull_eval,sub_eq_zero]
    exact he _ (hf (mem_image_of_mem _ (mem_univ i)))
  rw [Fintype.card_fin]
  exact (natDegree_sub_le _ _).trans_lt
    ((max_le (pull_degree γ Q f) (pull_degree γ R f)).trans_lt hu)

end
end Flagship.Folded

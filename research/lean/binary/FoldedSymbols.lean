import FoldedMessage

/-!
# Linear measurements left after prescribing a folded symbol
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

structure Frame (γ : ZMod p) (K L : ℕ) : Prop where
  prim : IsPrimitiveRoot γ (p-1)
  slots : K*L ≤ p-1
  width : 0 < K
  rows : 2 ≤ L

def symbol (γ : ZMod p) (K : ℕ) (f : Vec p d) (i : Fin L) : Vec p (K+1) :=
  Fin.cons (seed γ K i) (fun j => (form f).eval (slot γ i j))

def symbols (γ : ZMod p) (K L : ℕ) (f : Vec p d) :=
  (univ : Finset (Fin L)).image (symbol γ K f)

variable {i j : Fin L} {f g : Vec p d} {z y : Vec p (K+1)}

theorem Frame.seed_inj (ha : Frame γ K L) :
    Injective (seed γ K (L:=L)) := by
  intro i j h
  let v : Fin K := ⟨0,ha.width⟩
  exact (Prod.mk.inj (slot_inj ha.prim ha.slots (a₁ := (i,v)) (a₂ := (j,v))
    (by simp only [slot,h]))).1

theorem Frame.row_eq (ha : Frame γ K L)
    (hh : symbol γ K f i = symbol γ K g j) : i = j :=
  ha.seed_inj (by simpa only [symbol,Fin.cons_zero] using congrFun hh 0)

theorem Frame.fixed (ha : Frame γ K L) (hy : z ∈ symbols γ K L f) (hz : symbol γ K g i = z) :
    symbol γ K f i = z := by
  obtain ⟨j,_,he⟩ := mem_image.mp hy
  rwa [← ha.row_eq (he.trans hz.symm)]

def extra (γ : ZMod p) (j : Fin L) (hr : r ≤ K) (f : Vec p d) : Vec p r :=
  fun k => (form f).eval (slot γ j (Fin.castLE hr k))

theorem Frame.resolve (ha : Frame γ K L) (hij : i ≠ j) (hr : r ≤ K) (hd : d ≤ K+r)
    (hh : symbol γ K f i = symbol γ K g i) (ht : extra γ j hr f = extra γ j hr g) :
    f = g := by
  let v : Fin K ⊕ Fin r → Fin L × Fin K := Sum.elim (fun k => (i,k))
    (fun k => (j,Fin.castLE hr k))
  have hv : Injective v := by
    rintro (k|k) (l|l) he <;> simp [v,hij,Ne.symm hij] at he ⊢
    · exact he
    exact he
  have hf' := (slot_inj ha.prim ha.slots).comp hv
  apply form_injective
  refine sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf' ?_ ?_)
  · rintro (k|k)
    · have he := congrFun hh k.succ
      simp only [symbol, Fin.cons_succ] at he
      rw [eval_sub,sub_eq_zero]
      exact he
    rw [eval_sub,sub_eq_zero]
    exact congrFun ht k
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have := ha.width
  exact (natDegree_sub_le _ _).trans_lt
    ((max_le (form_degree f) (form_degree g)).trans_lt (by omega))

end
end Flagship.Folded

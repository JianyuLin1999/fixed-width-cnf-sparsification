import BlockScreen

/-!
# Multiplying the gain by a new disjoint constraint
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

theorem Family.apply_screen (T : Family V k) (hk : 0 < k) (L : Screen V k)
    (hw : L.support ⊆ T.free) (ha : ∀ R ∈ T.sets, L.accepts R) :
    gain k L.loss * T.total ≤ T.value := by
  have he : T.required L.root :=
    ⟨subset_union_left.trans hw,fun R hr => (ha R hr).1⟩
  have h (v : V) (hv : v ∈ L.root \ L.alone) :
      ∃ F, T.required F ∧ F.card ≤ k ∧ v ∉ F ∧ L.keep v ⊆ F :=
    ⟨L.second v,⟨(L.inside hv).trans hw,fun R hr => (ha R hr).2.1 v hv⟩,L.row v hv⟩
  apply T.plus hk
  rw [Screen.loss,Nat.cast_sub L.cost_le,Nat.cast_pow]
  exact T.combined hk he L.size L.sub h fun R hr => (ha R hr).2.2

def Factor.attach (B : Factor V k) (hk : 0 < k) (L : Screen V k)
    (hd : Disjoint L.support B.sites) : Factor V k where
  sites := L.support ∪ B.sites
  accept := fun R => L.accepts R ∧ B.accept R
  away := by
    intro v hv R hr
    exact ⟨L.ignore (fun h => hv (mem_union_left _ h)) hr.1,
      B.away v (fun h => hv (mem_union_right _ h)) R hr.2⟩
  mult := gain k L.loss * B.mult
  nn := mul_nonneg (zero_le_one.trans (gain_one ..)) B.nn
  bound := by
    intro W H A b f hw hr ha hb hg ht
    let T : Family V k := ⟨B,W,H,A,b,f,subset_union_right.trans hw,hr,ha,hb,hg,
      fun R hR => (ht R hR).2⟩
    have hs : L.support ⊆ T.free := fun _ h => mem_sdiff.mpr
      ⟨hw (mem_union_left _ h),disjoint_left.mp hd h⟩
    rw [mul_assoc]
    exact T.apply_screen hk L hs fun R hR => (ht R hR).1

end Stability

end
end Flagship.Containers.Routing.Transversal

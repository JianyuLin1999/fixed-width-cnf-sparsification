import KeepLeading

/-!
# The hitting probability of a disjoint extra row
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

open Transversal

def missing (H : Graph V) (E X : Finset V) : ℝ :=
  if meets H X ∧ Disjoint E X then 1 else 0

theorem free_bit (hv : ∀ E ∈ H, v ∉ E) (X : Finset V) :
    meets H (insert v X) ↔ meets H X := by
  refine ⟨?_,fun h => Transversal.mono h (subset_insert ..)⟩
  intro h E he hd
  exact h E he (disjoint_left.mpr fun u hu hw => (mem_insert.mp hw).elim
    (fun hh => hv E he (hh ▸ hu)) (disjoint_left.mp hd hu))

theorem free_mean (hv : ∀ E ∈ H, v ∉ E) (hw : v ∈ W) (p : V → ℝ) :
    Transversal.chance H (W.erase v) p = Transversal.chance H W p := by
  rw [Transversal.chance,Transversal.chance,expose_erase hw]
  simp only [free_bit hv]
  ring

theorem missing_eq (ha : ∀ F ∈ H, Disjoint E F) (hs : E ⊆ W) (p : V → ℝ) :
    mean W p (missing H E) = rests p E * Transversal.chance H W p := by
  induction E using Finset.induction_on generalizing W with
  | empty => simp [missing,rests,Transversal.chance,mean]
  | @insert v E hn ih =>
    have hw := hs (mem_insert_self ..)
    have ht : ∀ F ∈ H, v ∉ F :=
      fun F hf => disjoint_left.mp (ha F hf) (mem_insert_self ..)
    have hh : ∀ F ∈ H, Disjoint E F :=
      fun F hf => (ha F hf).mono_left (subset_insert ..)
    have hk : E ⊆ W.erase v := fun _ h => mem_erase.mpr
      ⟨by rintro rfl; exact hn h,hs (mem_insert_of_mem h)⟩
    have h₀ : mean (W.erase v) p (missing H (insert v E)) =
        mean (W.erase v) p (missing H E) := by
      refine sum_congr rfl fun X hx => ?_
      have hv : v ∉ X := fun hv => notMem_erase _ _ (mem_powerset.mp hx hv)
      simp [missing,hv]
    have h₁ : (fun X => missing H (insert v E) (insert v X)) = fun _ => 0 := by
      funext X
      simp [missing]
    rw [expose_erase hw,h₀,h₁,mean_const,ih hh hk,free_mean ht hw,rests,rests,prod_insert hn]
    ring

theorem chance_insert (ha : ∀ F ∈ H, Disjoint E F) (hs : E ⊆ W) (p : V → ℝ) :
    Transversal.chance (insert E H) W p = (1 - rests p E) * Transversal.chance H W p := by
  rw [sub_mul,one_mul,←missing_eq ha hs,eq_sub_iff_add_eq,
    Transversal.chance,Transversal.chance,←Rounding.both]
  refine congrArg (mean W p) ?_
  funext X
  have ht : meets (insert E H) X ↔ meets H X ∧ ¬Disjoint E X := by
    simp only [meets,forall_mem_insert,and_comm]
  by_cases h : meets H X <;> by_cases hd : Disjoint E X <;> simp [ht,h,hd,missing]

end
end Flagship.Containers.Routing.Persistence

import KeepChoices

/-!
# Exact hitting weight for disjoint rows with tight local weights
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

theorem unique_choice (ha : ∀ F ∈ H, Disjoint E F) (W : Finset V) :
    Set.InjOn (fun i : V × Finset V => insert i.1 i.2) ↑(E ×ˢ terms H W) := by
  rintro ⟨u,X⟩ hx ⟨v,Y⟩ hy he
  obtain ⟨hu,hx⟩ := mem_product.mp hx
  obtain ⟨hv,hy⟩ := mem_product.mp hy
  change insert u X = insert v Y at he
  have h : u ∈ insert v Y := he ▸ mem_insert_self ..
  obtain rfl := (mem_insert.mp h).resolve_right (disjoint_left.mp (avoids ha hy) hu)
  have ht := congrArg (fun A => A.erase u) he
  simp only [erase_insert (disjoint_left.mp (avoids ha hx) hu),
    erase_insert (disjoint_left.mp (avoids ha hy) hu)] at ht
  exact Prod.ext rfl ht

theorem multiply (ha : ∀ F ∈ H, Disjoint E F) (hs : E ⊆ W) (q : V → ℝ) :
    termWeight (insert E H) W q = (∑ v ∈ E, q v) * termWeight H W q := by
  rw [termWeight,termWeight,all_choices ha hs,sum_image (unique_choice ha W),
    sum_product,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum]
  exact sum_congr rfl fun R hr => prod_insert (disjoint_left.mp (avoids ha hr) hv)

theorem tight (ha : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → Disjoint E F)
    (hs : ∀ E ∈ H, E ⊆ W) (ht : ∀ E ∈ H, (∑ v ∈ E, q v) = 1 - rests p E) :
    Transversal.chance H W p = termWeight H W q := by
  induction H using Finset.induction_on with
  | empty =>
    have he : terms (∅ : Graph V) W = {∅} := by
      ext R
      simp only [terms,mem_filter,mem_powerset,minimal,meets,notMem_empty,
        IsEmpty.forall_iff,implies_true,true_and,mem_singleton]
      exact ⟨fun h => (h.2 ∅ (empty_subset R) trivial).symm,
        by rintro rfl; simp⟩
    simp [Transversal.chance,meets,termWeight,he,mean_const,product]
  | @insert E H he ih =>
    have h : E ∈ insert E H := mem_insert_self ..
    have hd : ∀ F ∈ H, Disjoint E F :=
      fun F hf => ha _ h _ (mem_insert_of_mem hf) (by rintro rfl;exact he hf)
    rw [chance_insert hd (hs E h),multiply hd (hs E h),ht _ h]
    rw [ih (fun _ hf _ hg => ha _ (mem_insert_of_mem hf) _ (mem_insert_of_mem hg))
      (fun _ hf => hs _ (mem_insert_of_mem hf)) (fun _ hf => ht _ (mem_insert_of_mem hf))]

end
end Flagship.Containers.Routing.Persistence

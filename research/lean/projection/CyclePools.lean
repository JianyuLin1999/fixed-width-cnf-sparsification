import LocalCriterion

/-!
# Splitting the two halves of each dual row across consecutive parts

The zero tests are local to pools. Orthogonality makes it impossible
to assemble a different admissible tag by mixing slots.
-/
namespace Robust.Design
open Finset Mixing
open scoped Classical
noncomputable section

abbrev Pool (r d : ℕ) := Fin r × Flagship.Dual.Row d

variable {r d w : ℕ} {z : Plan r d w}

def pool (x : Tag r d) (i : Fin r) : Pool r d :=
  (i,(x.val i).1,(x.val (finRotate r i)).2)

@[simp] theorem part (x : Tag r d) (i : Fin r) : (pool x i).1 = i := rfl

theorem different_slots (hz : z ∈ plans r d w) {i j : Fin w} {u v : Fin r}
    (h : pool (z i) u = pool (z j) v) : i = j := by
  have he : u = v := congrArg Prod.fst h
  subst v
  by_contra he
  exact first_ne hz he u (congrArg (fun p => p.2.1) h)

theorem pools_inj {x y : Tag r d} (h : ∀ i, pool x i = pool y i) : x = y := by
  apply Subtype.ext
  funext i
  apply Prod.ext
  · exact congrArg (fun p => p.2.1) (h i)
  obtain ⟨j,rfl⟩ := (finRotate r).surjective i
  exact congrArg (fun p => p.2.2) (h j)

theorem along_cycle {A : Type} (hr : 0 < r) (f : Fin r → A)
    (h : ∀ i, f (finRotate r i) = f i) : ∃ a, ∀ i, f i = a := by
  cases r with
  | zero => omega
  | succ n =>
    refine ⟨f 0,?_⟩
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      exact (congrArg f he.symm).trans ((h i.castSucc).trans ih)

theorem unmixed (hr : 0 < r) (hz : z ∈ plans r d w)
    {b : Tag r d} {f : Fin r → Fin w}
    (h : ∀ i, pool b i = pool (z (f i)) i) :
    ∃ j, z j = b ∧ ∀ i, f i = j := by
  have hh (i : Fin r) : f (finRotate r i) = f i := by
    let j := finRotate r i
    have h₁ : (b.val j).1 = ((z (f j)).val j).1 := congrArg (fun p => p.2.1) (h j)
    have h₂ : (b.val j).2 = ((z (f i)).val j).2 := congrArg (fun p => p.2.2) (h i)
    have h₃ := mem_diagonal.mp b.property j
    rw [h₁,h₂,relation hz] at h₃
    by_contra he
    rw [if_neg (show f j ≠ f i from he)] at h₃
    exact zero_ne_one h₃
  obtain ⟨j,hj⟩ := along_cycle hr f hh
  exact ⟨j,pools_inj (fun i => by rw [← hj i,← h i]),hj⟩

end
end Robust.Design

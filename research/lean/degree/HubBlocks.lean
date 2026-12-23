import HubUniform

/-!
# Realizing the extra vertices in a finite product
-/
namespace Flagship.Containers.Routing.Hub
open Finset Function Fragments
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H A G : Graph V} {W U E S T B : Finset V}
variable {m r l : ℕ} {a q c x κ : ℝ}

theorem different {i j : Fin m} (h : i ≠ j) (W U : Finset V) :
    Disjoint (line i W) (line j U) := by
  refine disjoint_left.mpr fun z hz hu => ?_
  exact h ((in_copy.mp hz).2.trans (in_copy.mp hu).2.symm)

abbrev Rows (V : Type u) (r m : ℕ) := (V × Fin (r+1)) × Fin (m+1)

theorem extend [Fintype V] (ha : 0 ≤ a) (hq : 0 < q) (hr : ranked H W r)
    (hh : Heavy q x H) (v : V) (hx : x ≤ m * (min q 1)^r) :
    ∃ A : Graph (Rows V r m), Based A univ ∧ (∀ E ∈ A, E.card = r) ∧
      Heavy q x A ∧ loss (odds a) A univ ≤ loss (odds a) H W := by
  let b : Fin (r+1) := 0
  let j : Fin (m+1) := 0
  let T : Finset (V × Fin (r+1)) := {v} ×ˢ univ
  let B : Fin m → Finset (Rows V r m) := fun i => line i.succ T
  have hb (i : Fin m) : B i ⊆ univ ∧ Disjoint (line j (line b W)) (B i) ∧
      r ≤ (B i).card := by
    refine ⟨subset_univ _,different (Fin.succ_ne_zero i).symm _ _,?_⟩
    simp [B,line,T]
  have hd (i k : Fin m) (h : i ≠ k) : Disjoint (B i) (B k) :=
    different (fun e => h (Fin.succ_injective _ e)) _ _
  have h := make_uniform ha hq (sheet_rank (sheet_rank hr b) j)
    (sheet_heavy j hq.le (sheet_heavy b hq.le hh)) (subset_univ _) B hb hd hx
  simpa only [sheet_loss] using h

end
end Flagship.Containers.Routing.Hub

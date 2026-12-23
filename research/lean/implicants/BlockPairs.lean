import BlockSigns

/-!
# Submodularity on opposite signs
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

variable {L M K : Graph (Lit V)} {P' Q' R' : Finset (Lit V)}
variable {c' g' f' : Finset (Lit V) → ℝ}

def opposite (f : Finset (Lit V) → ℝ) :=
  ∀ v Q, f (insert (v,true) (insert (v,false) Q)) + f Q ≤
    f (insert (v,true) Q) + f (insert (v,false) Q)

theorem opposite_insert (hf : opposite f') (l : Lit V) :
    opposite (fun Q => f' (insert l Q)) := by
  intro v Q
  dsimp only
  rw [insert_comm l (v,true),insert_comm l (v,false),insert_comm l (v,true)]
  exact hf v (insert l Q)

theorem one_sign (h : coherent R') (hs : R' ⊆ insert (v,true) (insert (v,false) Q')) :
    R' ⊆ insert (v,true) Q' ∨ R' ⊆ insert (v,false) Q' := by
  by_cases hv : (v,true) ∈ R'
  · left
    intro l hl
    rcases mem_insert.mp (hs hl) with rfl | ht
    · exact mem_insert_self ..
    rcases mem_insert.mp ht with rfl | ht
    · exact (h v hv hl).elim
    exact mem_insert_of_mem ht
  right
  intro l hl
  exact (mem_insert.mp (hs hl)).resolve_left fun e => hv (e ▸ hl)

theorem opposite_peak (hl : ∀ R ∈ L, coherent R) (c' : Finset (Lit V) → ℝ) :
    opposite (peak L c') := by
  intro v Q
  have hx : peak L c' (insert (v,true) (insert (v,false) Q)) ≤
      max (peak L c' (insert (v,true) Q)) (peak L c' (insert (v,false) Q)) := by
    refine peak_le ((peak_nn ..).trans (le_max_left ..)) ?_
    intro R hr hs
    rcases one_sign (hl _ hr) hs with h|h
    · exact (below hr h c').trans (le_max_left ..)
    exact (below hr h c').trans (le_max_right ..)
  have hy := le_min (peak_mono L c' (subset_insert (v,true) Q))
    (peak_mono L c' (subset_insert (v,false) Q))
  exact (add_le_add hx hy).trans_eq (max_add_min ..)

end
end Flagship.Containers.Routing.Transversal

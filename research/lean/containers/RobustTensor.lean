import RobustSheet

/-!
# Amplification by independent copies preserves all constants
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

def many (H : Graph V) (K : Finset (Fin m)) := K.biUnion fun i => sheet i H

def ground (W : Finset V) (K : Finset (Fin m)) := K.biUnion fun i => line i W

variable {K : Finset (Fin m)} {i : Fin m}

theorem new_disjoint (W : Finset V) (hi : i ∉ K) : Disjoint (line i W) (ground W K) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
  have he : i = j := (in_copy.mp hz).2.trans (in_copy.mp hj').2.symm
  exact hi (he.symm ▸ hj)

theorem many_rank (hr : ranked H W r) (K : Finset (Fin m)) :
    ranked (many H K) (ground W K) r := by
  intro D hd
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hd
  obtain ⟨hn,hs,hu⟩ := sheet_rank hr i D h
  exact ⟨hn, hs.trans (subset_biUnion_of_mem (fun j => line j W) hi),hu⟩

theorem many_loss (hr : ranked H W r) (K : Finset (Fin m)) (ht : 0 ≤ t) :
    loss t (many H K) (ground W K) = K.card * loss t H W := by
  induction K using Finset.induction_on with
  | empty => simp [loss,many,ground,downMass,downWeight,Legal]
  | @insert i K hi ih =>
    rw [show many H (insert i K) = sheet i H ∪ many H K by rw [many,biUnion_insert];rfl,
      show ground W (insert i K) = line i W ∪ ground W K by rw [ground,biUnion_insert];rfl,
      loss_add (sheet_rank hr i).base (new_disjoint W hi) (many_rank hr K).base ht,
      ih,sheet_loss,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    ring

theorem many_heavy (hr : ranked H W r) (K : Finset (Fin m)) (hq : 0 ≤ q)
    (h : Heavy q x H) : Heavy q (K.card*x) (many H K) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact fun G _ => bill_pos hq G
  | @insert i K hi ih =>
    rw [show many H (insert i K) = sheet i H ∪ many H K by rw [many,biUnion_insert];rfl,
      card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      show ((K.card:ℝ)+1)*x = x + K.card*x by ring]
    exact Heavy.add (sheet_rank hr i).base (new_disjoint W hi) (many_rank hr K).base
      (sheet_heavy i hq h) ih hq

end
end Flagship.Containers.Routing

import TilingCheck

/-!
# From a successful recursive check to a partition with a specified number of pieces
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}

theorem count_get {α : Type} (f : α → Bool) (L : List α) :
    L.countP f = ∑ i : Fin L.length, if f (L.get i) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons z L ih =>
    change _ = ∑ i : Fin (L.length+1), if f ((z :: L).get i) then 1 else 0
    rw [List.countP_cons,Fin.sum_univ_succ,ih,add_comm]
    rfl

def verify (s : ℕ) (L : List (Box t b)) :=
  check L && L.all (fun z => decide (s ≤ lengthScore z))

theorem verified {L : List (Box t b)} (hv : verify s L = true) :
    Tiling L.get s := by
  rw [verify,Bool.and_eq_true,List.all_eq_true] at hv
  constructor
  · intro w
    have hc := count_one L hv.1 w
    rw [count_get] at hc
    simp only [decide_eq_true_eq,sum_boole] at hc
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    have he (j : Fin L.length) : Fits (L.get j) w ↔ j = i := by
      have := congrArg (fun s => j ∈ s) hi
      simpa using this
    exact ⟨i,(he i).mpr rfl,fun j => (he j).mp⟩
  intro i
  rw [← score_eq]
  exact of_decide_eq_true (hv.2 _ (List.get_mem L i))

theorem certificate {L : List (Box t b)} (hv : verify s L = true) :
    Tiled t b s ∧ ∃ C : Fin L.length → CNF (t*b), Scheme C s ∧ Bounded C 1 := by
  have ht := verified hv
  refine ⟨⟨Fin L.length,inferInstance,L.get,ht⟩,?_⟩
  have hh := ht.assembly
  rw [Fintype.card_fin] at hh
  exact hh

end
end Flagship.Binary.Multiplicity.Boxes

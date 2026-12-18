import TilingProducts

/-!
# A recursive finite check of all fibres of a proposed list of boxes
-/
namespace Flagship.Binary.Multiplicity.Boxes
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n m i j k : ℕ} {u v : Fin t} {a d e : Fin b}
variable {w : Pattern t b} {A : Assignment (t*b)} {o : Option (Fin b)}
variable {ι κ : Type} {g : ι → Fin t → Cell b} {h : κ → Fin n → Cell b}

abbrev Box (t b : ℕ) := Fin t → Cell b

def alphabet (b : ℕ) := none :: (List.finRange b).map some

theorem letter (o : Option (Fin b)) : o ∈ alphabet b := by
  cases o <;> simp [alphabet]

def Cell.test : Cell b → Option (Fin b) → Bool
  | .point z, y => y == z
  | .arm a d, y => y == none || y == some a || y == some d

theorem Cell.correct (c : Cell b) (o : Option (Fin b)) : c.test o = true ↔ c.accepts o := by
  cases c <;> simp [test,accepts,or_assoc]

def lengthScore : ∀ {t}, Box t b → ℕ
  | 0, _ => 0
  | _+1, z => (z 0).gain + lengthScore (Fin.tail z)

theorem score_eq (z : Box t b) : lengthScore z = gain z := by
  induction t with
  | zero => simp [lengthScore,gain]
  | succ n ih =>
    rw [lengthScore,gain,Fin.sum_univ_succ,ih]
    rfl

def check : ∀ {t}, List (Box t b) → Bool
  | 0, L => L.length == 1
  | _+1, L => (alphabet b).all fun o =>
      check ((L.filter (fun z => (z 0).test o)).map (@Fin.tail _ (fun _ => Cell b)))

theorem count_one (L : List (Box t b)) (hc : check L = true) (w : Pattern t b) :
    L.countP (fun z => decide (Fits z w)) = 1 := by
  induction t with
  | zero =>
    have he (z : Box 0 b) : Fits z w := fun i => Fin.elim0 i
    simpa [he] using (show L.length = 1 by simpa [check] using hc)
  | succ n ih =>
    rw [check,List.all_eq_true] at hc
    have hi := ih _ (hc _ (letter (w 0))) (Fin.tail w)
    rw [List.countP_map,List.countP_filter] at hi
    refine Eq.trans ?_ hi
    congr 1
    funext z
    rw [Bool.eq_iff_iff]
    simp only [comp_apply,Bool.and_eq_true,decide_eq_true_eq,Cell.correct]
    constructor
    · intro h
      exact ⟨fun i => h i.succ,h 0⟩
    rintro ⟨hs,hz⟩ i
    exact Fin.cases hz hs i

end
end Flagship.Binary.Multiplicity.Boxes

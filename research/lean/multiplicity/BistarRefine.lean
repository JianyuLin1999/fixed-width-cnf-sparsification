import BistarEncode
import BistarInduction

/-!
# Refinement preserves the exact number of pieces accepting each point
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {F : Fin m → CNF n} {ι : Type}

def Atomic (s : ℕ) (G : CNF n) :=
  ∃ A J, Shape univ s J ∧ G = formula A J

def Hit (G : CNF n) (A : Assignment n) : ℕ := if A ∈ sol G then 1 else 0

theorem load_sum (F : Fin m → CNF n) (A : Assignment n) :
    Multiplicity.load F A = ∑ i, Hit (F i) A := by
  simp [Multiplicity.load,Hit]

theorem reindex [Fintype ι] (g : ι → CNF n) (hg : ∀ i, Atomic s (g i)) :
    ∃ k, ∃ F : Fin k → CNF n, (∀ i, Atomic s (F i)) ∧
      ∀ A, Multiplicity.load F A = ∑ i, Hit (g i) A := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,g ∘ e,fun i => hg (e i),fun A => ?_⟩
  rw [load_sum]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem Normal.realize (h : Normal univ s S) :
    ∃ k, ∃ F : Fin k → CNF n, (∀ i, Atomic s (F i)) ∧
      ∀ A, Multiplicity.load F A = if A ∈ S then 1 else 0 := by
  induction h with
  | empty =>
    exact ⟨0,fun _ => ∅,fun i => Fin.elim0 i,fun A => by simp [load_sum]⟩
  | @atom J A hj =>
    refine ⟨1,fun _ => formula A J,fun _ => ⟨A,J,hj,rfl⟩,fun B => ?_⟩
    rw [← formula_test hj]
    simp [load_sum,Hit]
  | @union S T hd _ _ ih it =>
    obtain ⟨p,F,hF,hf⟩ := ih
    obtain ⟨q,G,hG,hg⟩ := it
    let R := Sum.elim F G
    have hr (i) : Atomic s (R i) := by cases i with
      | inl j => exact hF j
      | inr j => exact hG j
    obtain ⟨k,H,hH,hh⟩ := reindex R hr
    refine ⟨k,H,hH,fun A => ?_⟩
    rw [hh,Fintype.sum_sum_type]
    change (∑ i, Hit (F i) A) + (∑ i, Hit (G i) A) = _
    rw [←load_sum,←load_sum,hf,hg]
    by_cases ha : A ∈ S
    · simp [ha,disjoint_left.mp hd ha]
    simp [ha]

theorem refine_family (F : Fin m → CNF n) (hw : ∀ i, width 2 (F i))
    (hs : ∀ i, (F i).card + s ≤ n) :
    ∃ k, ∃ H : Fin k → CNF n, (∀ i, Atomic s (H i)) ∧
      Multiplicity.load H = Multiplicity.load F := by
  choose a g ha he using fun i => (normal_form (hw i) (hs i)).realize
  let f := fun p : Σ i, Fin (a i) => g p.1 p.2
  obtain ⟨k,H,hH,h⟩ := reindex f (s:=s) (fun p => ha p.1 p.2)
  refine ⟨_,H,hH,funext fun A => ?_⟩
  rw [h,load_sum,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  change ∑ j, Hit (g i j) A = Hit (F i) A
  rw [←load_sum,he]
  simp [Hit]

end
end Flagship.Binary.Stars

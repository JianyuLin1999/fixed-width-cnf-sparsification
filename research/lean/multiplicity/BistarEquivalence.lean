import BistarRefine
import OverlapEntropy

/-!
# An exact representation theorem, with pointwise load bounds
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {F : Fin m → CNF n} {ι : Type}

theorem Atomic.narrow (h : Atomic s G) : width 2 G := by
  obtain ⟨A,J,_,rfl⟩ := h
  exact formula_width _ _

theorem Atomic.budget (h : Atomic s G) : G.card+s ≤ n := by
  obtain ⟨A,J,hJ,rfl⟩ := h
  exact formula_budget hJ _

theorem positive_load : 0 < Multiplicity.load F A ↔ A ∈ covered F := by
  simp [Multiplicity.load,card_pos,Rate.covered,Finset.Nonempty]

def Represents (F : Fin m → CNF n) (S : Finset (Assignment n)) (L : ℕ) :=
  covered F = ↑S ∧ ∀ A, Multiplicity.load F A ≤ L

def Feasible (s L : ℕ) (S : Finset (Assignment n)) :=
  ∃ m, ∃ F : Fin m → CNF n, Represents F S L ∧
    (∀ i, width 2 (F i)) ∧ ∀ i, (F i).card+s ≤ n

theorem exact_iff : Feasible s L S ↔
    ∃ m, ∃ F : Fin m → CNF n, Represents F S L ∧ ∀ i, Atomic s (F i) := by
  constructor
  · rintro ⟨_,F,⟨hc,hl⟩,hw,hs⟩
    obtain ⟨m,H,hH,he⟩ := refine_family F hw hs
    refine ⟨m,H,⟨?_,fun A => by rw [he]; exact hl A⟩,hH⟩
    ext A
    rw [←hc,←positive_load,←positive_load,he]
  rintro ⟨m,F,h,hf⟩
  exact ⟨_,F,h,fun i => (hf i).narrow,fun i => (hf i).budget⟩

theorem price_iff {t b : ℕ} :
    (L:ℝ) ∈ prices t b s ↔ Feasible s L (models (blocks t b)) := by
  have he : (↑(models (blocks t b)) : Set _) = sol (blocks t b) := by
    ext A; simp
  constructor
  · rintro ⟨_,F,hf,hl⟩
    exact ⟨_,F,⟨hf.exact_cover.trans he.symm,fun A => by exact_mod_cast hl A⟩,
      hf.narrow,hf.budget⟩
  rintro ⟨_,F,⟨hc,hl⟩,hw,hs⟩
  exact ⟨_,F,⟨hc.trans he,hw,hs⟩,fun A => by exact_mod_cast hl A⟩

end
end Flagship.Binary.Stars

import BlockPeak

/-!
# Consistent literal sets and the two coordinates of one variable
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

def coherent (T : Finset (Lit V)) := ∀ v, (v,true) ∈ T → (v,false) ∉ T

def literals (W : Finset V) : Finset (Lit V) := W ×ˢ univ

def assign (Y : Finset V) (v : V) : Bool := decide (v ∈ Y)

def truth (W Y : Finset V) : Finset (Lit V) := W.image fun v => (v,assign Y v)

def bias (p : V → ℝ) (l : Lit V) := if l.2 then p l.1 else 1-p l.1

omit [DecidableEq V] in
theorem valid_bias (hp : Valid p) : Valid (bias p) := by
  rintro ⟨v,s⟩
  obtain ⟨h₁,h₂⟩ := hp v
  cases s <;> simp [bias] <;> constructor <;> linarith

omit [DecidableEq V] in
theorem allowed (W : Finset V) (l : Lit V) : l ∈ literals W ↔ l.1 ∈ W := by
  simp [literals]

theorem in_truth (W Y : Finset V) (l : Lit V) :
    l ∈ truth W Y ↔ l.1 ∈ W ∧ assign Y l.1 = l.2 := by
  rcases l with ⟨v,i⟩
  simp [truth]

theorem truth_coherent (W Y : Finset V) : coherent (truth W Y) := by
  intro v ht hf
  have ht' := (in_truth ..).mp ht
  have hf' := (in_truth ..).mp hf
  simp [ht'.2] at hf'

theorem add_literals (W : Finset V) (v : V) :
    literals (insert v W) = insert (v,true) (insert (v,false) (literals W)) := by
  ext ⟨u,i⟩
  cases i <;> simp [allowed]

theorem choose_true (hv : v ∉ W) (Y : Finset V) :
    truth (insert v W) (insert v Y) = insert (v,true) (truth W Y) := by
  ext ⟨u,i⟩
  by_cases ht : u = v
  · subst u
    cases i <;> simp [in_truth,assign,hv]
  simp [in_truth,assign,ht]

theorem choose_false (hv : v ∉ Y) (W : Finset V) :
    truth (insert v W) Y = insert (v,false) (truth W Y) := by
  ext ⟨u,i⟩
  by_cases ht : u = v
  · subst u
    cases i <;> simp [in_truth,assign,hv]
  simp [in_truth,assign,ht]

end
end Flagship.Containers.Routing.Transversal

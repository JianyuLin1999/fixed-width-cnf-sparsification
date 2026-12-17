import QuerySparsity
import BinaryCounts

/-!
# The width-two block formed by all pairs missed by every letter
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


def pos (i : Fin m) (v : Fin h) := (finProdFinEquiv (i,v),true)
def clause (i : Fin m) (v u : Fin h) : Clause (m*h) := {pos i v,pos i u}

@[simp] theorem pos_eq : pos i v = pos j u ↔ i = j ∧ v = u := by simp [pos]

def separated (Y : Alphabet h M) (v u : Fin h) :=
  v ≠ u ∧ ∀ y, v ∈ Y y → u ∉ Y y

def input (m : ℕ) (Y : Alphabet h M) : CNF (m*h) :=
  univ.filter fun c => ∃ i : Fin m, ∃ v u : Fin h, separated Y v u ∧ c = clause i v u

theorem input_iff {c : Clause (m*h)} : c ∈ input m Y ↔
    ∃ i : Fin m, ∃ v u : Fin h, separated Y v u ∧ c = clause i v u := by
  simp only [input,mem_filter,mem_univ,true_and]

theorem clause_size (i : Fin m) (hv : v ≠ u) : (clause i v u).card = 2 :=
  card_eq_two.mpr ⟨_,_,by simpa using hv,rfl⟩

def sample (Y : Alphabet h M) (w : Fin m → Fin M) : Assignment (m*h) :=
  fun v => if knows Y w (finProdFinEquiv.symm v) then false else true

@[simp] theorem sample_zero {p : Fin m × Fin h} :
    sample Y w (finProdFinEquiv p) = false ↔ knows Y w p := by simp [sample]

@[simp] theorem sample_true {p : Fin m × Fin h} :
    sample Y w (finProdFinEquiv p) = true ↔ ¬knows Y w p := by simp [sample]

theorem sample_sol (Y : Alphabet h M) (w : Fin m → Fin M) : sample Y w ∈ sol (input m Y) := by
  intro c hc
  obtain ⟨i,v,u,⟨_,h⟩,rfl⟩ := input_iff.mp hc
  by_cases hv : v ∈ Y (w i)
  · exact ⟨pos i u,by simp [clause],sample_true.mpr (h _ hv)⟩
  exact ⟨pos i v,by simp [clause],sample_true.mpr hv⟩

def test (Y : Alphabet h M) (I : Finset (Fin m)) (z : Fin m → Fin M)
    (D : Finset (Fin m × Fin h)) : Assignment (m*h) :=
  fun x => let p := finProdFinEquiv.symm x
           if p.1 ∈ I then (if p ∈ D then false else true) else sample Y z x

theorem test_open (p : Fin m × Fin h) (hp : p.1 ∈ I) :
    test Y I z D₀ (finProdFinEquiv p) = if p ∈ D₀ then false else true := by simp [test,hp]

theorem test_closed (hf : Frozen I W) (hw : w ∈ W) (hz : z ∈ W)
    (p : Fin m × Fin h) (hp : p.1 ∉ I) :
    test Y I z D₀ (finProdFinEquiv p) = sample Y w (finProdFinEquiv p) := by
  simp [test,hp,sample,knows,hf _ hz _ hw _ hp]

theorem pair_fails (hs : sol G ⊆ sol (input m Y)) (hi : i ∈ I) (he : separated Y v u) :
    test Y I z {(i,v),(i,u)} ∉ sol G := by
  intro ha
  obtain ⟨l,hl,hh⟩ := hs ha _ (input_iff.mpr ⟨i,v,u,he,rfl⟩)
  simp only [clause,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl <;> simp [test,pos,hi] at hh

end
end Flagship.Binary

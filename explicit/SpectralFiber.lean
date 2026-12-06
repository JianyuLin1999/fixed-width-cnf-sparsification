import ExplicitGeometry
import Mathlib.LinearAlgebra.Lagrange

namespace ExplicitSpectrum
open Finset Polynomial
open scoped Classical
variable {F X : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X] {k : ℕ}

/-- Supply an arbitrary value at one extra column and interpolate. -/
theorem fiber_lower (x : X ↪ F) (I : Finset X) (hI : I.card+1=k)
    (room : I.card < Fintype.card X) (y : X → F) :
    Fintype.card F ≤ (univ.filter fun f : Fin k → F =>
        ∀ c ∈ I, (ExplicitCNF.poly f).eval (x c)=y c).card := by
  classical
  obtain ⟨a,ha⟩ : ∃ a : X, a ∉ I := by
    by_contra! hh
    have : I = univ := eq_univ_iff_forall.mpr hh
    simp [this] at room
  let J := insert a I
  have card : J.card = k := by simpa [J,ha] using hI
  have ep (b : F) : ∃ f : Fin k → F, (∀ c ∈ I, (ExplicitCNF.poly f).eval (x c) = y c) ∧
                      (ExplicitCNF.poly f).eval (x a) = b := by
    let z (c : X) := if c=a then b else y c
    let g := Lagrange.interpolate J x z
    have deg : g.degree < k := by
      rw [←card]
      exact Lagrange.degree_interpolate_lt _ x.injective.injOn
    let g' : degreeLT F k := ⟨g,mem_degreeLT.mpr deg⟩
    let f := degreeLTEquiv F k g'
    have gg : ExplicitCNF.poly f = g :=
      congrArg Subtype.val ((degreeLTEquiv F k).symm_apply_apply g')
    refine ⟨f,?_,?_⟩
    · intro c hc
      rw [gg]
      have ca : c ≠ a := fun e => ha (e ▸ hc)
      have := Lagrange.eval_interpolate_at_node z (s:=J) x.injective.injOn (i:=c) (mem_insert_of_mem hc)
      simpa only [z,if_neg ca] using this
    · rw [gg]
      have := Lagrange.eval_interpolate_at_node z (s:=J) x.injective.injOn (i:=a) (mem_insert_self ..)
      simpa only [z,if_pos rfl] using this
  choose f fi fa using ep
  let U := univ.filter fun g : Fin k → F => ∀ c ∈ I, (ExplicitCNF.poly g).eval (x c)=y c
  let inj (b : F) : U := ⟨f b,mem_filter.mpr ⟨mem_univ _,fi b⟩⟩
  have mono : Function.Injective inj := by
    intro b c eq
    have e : f b = f c := congrArg Subtype.val eq
    rw [← fa b,←fa c,e]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective inj mono

/-- The lower count is sharp since a further point value determines the polynomial. -/
theorem fiber_exact (x : X ↪ F) (I : Finset X) (hI : I.card+1=k)
    (room : I.card < Fintype.card X) (y : X → F) :
    (univ.filter fun f : Fin k → F => ∀ c ∈ I,
        (ExplicitCNF.poly f).eval (x c)=y c).card = Fintype.card F := by
  classical
  apply Nat.le_antisymm _ (fiber_lower x I hI room y)
  obtain ⟨a,ha⟩ : ∃ a : X, a ∉ I := by
    by_contra! hh
    have : I=univ := eq_univ_iff_forall.mpr hh
    simp [this] at room
  let J := insert a I
  have card : J.card=k := by simpa [J,ha] using hI
  let U := univ.filter fun f : Fin k → F => ∀ c ∈ I, (ExplicitCNF.poly f).eval (x c)=y c
  let extra (f : U) := (ExplicitCNF.poly f.1).eval (x a)
  have mono : Function.Injective extra := by
    intro f g eq
    have ef := (mem_filter.mp f.2).2
    have eg := (mem_filter.mp g.2).2
    have hfg : ExplicitCNF.poly f.1 = ExplicitCNF.poly g.1 := by
      apply Polynomial.eq_of_degrees_lt_of_eval_index_eq J x.injective.injOn
      · rw [card]; exact ExplicitCNF.poly_degree _
      · rw [card]; exact ExplicitCNF.poly_degree _
      · intro c hc
        rcases mem_insert.mp hc with rfl|hc
        · exact eq
        · exact (ef c hc).trans (eg c hc).symm
    exact Subtype.ext ((degreeLTEquiv F k).symm.injective (Subtype.ext hfg))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective extra mono

#print axioms fiber_exact
#print axioms fiber_lower
end ExplicitSpectrum

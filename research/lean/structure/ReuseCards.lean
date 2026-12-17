import TreeRouting

/-!
# An acceptance certificate with a set of compulsory absences
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

def tag (q b t : ℝ) (S : Finset V) (G : Graph V) : ℝ :=
  Real.exp (2*b^2*t*bill q G - 2*b*q*t*S.card)

/-- The deterministic certificate covers every trigger. The random variable X
only determines which certificates are available to enforce absences. -/
def CardOK (P : Finset V → Prop) (U W S : Finset V) (G : Graph V) : Prop :=
  S ⊆ U ∧ Based G U ∧ (∀ Y ⊆ W, Disjoint Y S → Legal G Y → P Y)

def Menu (P : Finset V → Prop) (U W X : Finset V) (q b t c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (D : ι → Finset V) (L : ι → Graph V),
   (∀ i, CardOK P U W (D i) (L i)) ∧
   (∀ Y ⊆ W, P (X ∪ Y) → ∃ i, Disjoint Y (D i)) ∧
   ∑ i, tag q b t (D i) (L i) ≤ c

theorem Menu.nn (h : Menu P U W X q b t c) : 0 ≤ c := by
  obtain ⟨_,_,D,L,_,_,hc⟩ := h
  exact (sum_nonneg (fun _ _ => (Real.exp_pos _).le)).trans hc

theorem Menu.relax (h : Menu P U W X q b t c) (hc : c ≤ d) :
    Menu P U W X q b t d := by
  obtain ⟨ι,f,D,L,hD,hL,hw⟩ := h
  exact ⟨ι,f,D,L,hD,hL,hw.trans hc⟩

theorem silent (h : ∀ Y ⊆ W, ¬ P (X ∪ Y)) : Menu P U W X q b t 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim,fun i => i.elim,
    fun Y hy hh => (h Y hy hh).elim,?_⟩
  simp

theorem alone (h : CardOK P U W S G)
    (hh : ∀ Y ⊆ W, P (X ∪ Y) → Disjoint Y S) :
    Menu P U W X q b t (tag q b t S G) := by
  refine ⟨Unit,inferInstance,fun _ => S,fun _ => G,fun _ => h,
    fun Y hy hp => ⟨(),hh Y hy hp⟩,?_⟩
  simp

theorem direct (h : Based G U) (hh : ∀ Y ⊆ W, Legal G Y → P Y) :
    Menu P U W X q b t (Real.exp (2*b^2*t*bill q G)) := by
  have h0 : CardOK P U W ∅ G := ⟨empty_subset _,h,fun Y hy _ => hh Y hy⟩
  simpa [tag] using alone (X:=X) (q:=q) (b:=b) (t:=t) h0
    (fun Y _ _ => disjoint_empty_right _)

theorem Menu.change (h : Menu P U W X q b t c) (hu : U ⊆ T)
    (hf : ∀ Y ⊆ W, P Y → Q Y)
    (hb : ∀ Y ⊆ W, Q (X ∪ Y) → P (X ∪ Y)) :
    Menu Q T W X q b t c := by
  obtain ⟨ι,f,D,L,hD,hL,hw⟩ := h
  refine ⟨ι,f,D,L,?_,fun Y hy hh => hL Y hy (hb Y hy hh),hw⟩
  intro i
  obtain ⟨ha,hl,he⟩ := hD i
  exact ⟨ha.trans hu,fun F hF => ⟨(hl F hF).1,(hl F hF).2.trans hu⟩,
    fun Y hy hd hj => hf Y hy (he Y hy hd hj)⟩

end
end Flagship.Containers.Routing.Reused

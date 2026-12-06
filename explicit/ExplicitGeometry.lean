import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finset.Powerset

namespace ExplicitCNF
open Polynomial Finset
set_option linter.unusedSectionVars false
variable {F X : Type*} [Field F] [Fintype X] [DecidableEq X] [DecidableEq F] {k : ℕ}

noncomputable def poly (f : Fin k → F) : F[X] := ((degreeLTEquiv F k).symm f).1
-- Distinguish the type parameter X (columns) from the polynomial indeterminate.
theorem poly_degree (f : Fin k → F) : (poly f).degree < k :=
  mem_degreeLT.mp ((degreeLTEquiv F k).symm f).2

noncomputable def graph (x : X ↪ F) (f : Fin k → F) : Finset (X × F) :=
  univ.map ⟨fun c => (c,(poly f).eval (x c)), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem mem_graph (x : X ↪ F) (f : Fin k → F) (c : X) (y : F) :
    (c,y) ∈ graph x f ↔ (poly f).eval (x c) = y := by
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    change (a,(poly f).eval (x a)) = (c,y) at ha
    exact (congrArg (fun z : X × F => (poly f).eval (x z.1)) ha).symm.trans (congrArg Prod.snd ha)
  · intro h
    exact Finset.mem_map.mpr ⟨c,mem_univ _,Prod.ext rfl h⟩

@[simp] theorem card_graph (x : X ↪ F) (f : Fin k → F) :
    (graph x f).card = Fintype.card X := by simp [graph]

theorem cols_inj (x : X ↪ F) {f : Fin k → F} {e : Finset (X × F)}
    (h : e ⊆ graph x f) : Set.InjOn Prod.fst (↑e : Set (X × F)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc (eq : a=c)
  subst c
  have hb := (mem_graph x f a b).mp (h ha)
  have hd := (mem_graph x f a d).mp (h hc)
  simp [hb.symm.trans hd]

theorem eq_of_common (x : X ↪ F) {f g : Fin k → F} {e : Finset (X × F)}
    (card : k ≤ e.card) (ef : e ⊆ graph x f) (eg : e ⊆ graph x g) : f = g := by
  classical
  let I := e.image Prod.fst
  have size : I.card = e.card := card_image_of_injOn (cols_inj x ef)
  have l : (k : WithBot ℕ) ≤ I.card := WithBot.coe_le_coe.mpr (size ▸ card)
  have eq : poly f = poly g := Polynomial.eq_of_degrees_lt_of_eval_index_eq I
    x.injective.injOn ((poly_degree f).trans_le l) ((poly_degree g).trans_le l) (by
      rintro c hc
      obtain ⟨⟨c,y⟩,hi,rfl⟩ := mem_image.mp hc
      exact ((mem_graph x f c y).mp (ef hi)).trans ((mem_graph x g c y).mp (eg hi)).symm)
  exact (degreeLTEquiv F k).symm.injective (Subtype.ext eq)

theorem graph_inj (x : X ↪ F) (hk : k ≤ Fintype.card X) :
    Function.Injective (graph x (k:=k)) := by
  intro f g h
  exact eq_of_common x ((card_graph x f).symm ▸ hk) (Finset.Subset.refl _) (h ▸ Finset.Subset.refl _)

end ExplicitCNF

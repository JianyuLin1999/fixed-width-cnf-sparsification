import FixedAlphabet

/-!
# A finite exact update with an input-independent set of admissible sides
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


abbrev Picture (J U : Type) := Grid J U → Color
abbrev Pack (J U : Type) := Finset (Rect J U)
abbrev Book (U : Type) := Finset (Finset U)

def Fits (P : Pack J U) (B : Book U) := ∀ A ∈ P, ∀ j, A j ∈ B

def paint (P : Pack J U) := P.biUnion cells

def revise (P : Pack J U) (x : Picture J U) (v : Grid J U) :=
  if v ∈ paint P then blue else x v

def gain (P : Pack J U) (x : Picture J U) :=
  ∑ v, flag (v ∈ paint P) * flag (x v = red)

def prior (J U : Type) [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U] (t : State) : Law (Picture J U) :=
  t.colors.iid _

structure Stage (J U X : Type) [Fintype J] [DecidableEq J] [DecidableEq U] [Fintype X] where
  book : Book U
  law : Law X
  play : Picture J U → X → Pack J U
  has : ∀ x w, Fits (play x w) book
  valid : ∀ x w, good (paint (play x w)) x

namespace Stage
variable (M : Stage J U X)

def out (x : Picture J U) (w : X) (v : Grid J U) := revise (M.play x w) x v

def hit (t : State) (v : Grid J U) := (prior J U t).E (fun x =>
  M.law.E fun w => flag (v ∈ paint (M.play x w)) * flag (x v = red))

def cost (t : State) := (prior J U t).E (fun x =>
  M.law.E fun w => ((M.play x w).card:ℝ))

def Runs (t z : State) (c : ℝ) :=
  (∀ (v : Grid J U) (f : Color → ℝ),
    (prior J U t).E (fun x => M.law.E fun w => f (M.out x w v)) = z.colors.E f) ∧
  M.cost t ≤ c * slice J U

omit [Fintype U] in
theorem increment (x : Picture J U) (w : X) (v : Grid J U) (f : Color → ℝ) :
    f (M.out x w v) = f (x v) + (flag (v ∈ paint (M.play x w)) * flag (x v = red)) *
      (f blue-f red) := by
  by_cases hv : v ∈ paint (M.play x w)
  · have he := M.valid x w v hv
    cases hx : x v <;>simp_all [out,revise]
  simp [out,revise,hv]

theorem runs {t z : State} (ha : z.a = t.a) (hp : ∀ v, M.hit t v = t.p - z.p)
    (hc : M.cost t ≤ c * slice J U) : M.Runs t z c := by
  refine ⟨?_,hc⟩
  intro v f
  have he : (prior J U t).E (fun x => f (x v)) = t.colors.E f :=
    Law.one (fun _ => t.colors) v f
  simp_rw [M.increment]
  simp only [Law.plus,Law.const,Law.mul',he]
  simp only [hit,Law.mul'] at hp
  rw [hp,State.average,State.average,State.θ,State.θ,ha]
  ring

theorem monotone {t z : State} {c d : ℝ} (h : M.Runs t z c) (h' : c ≤ d) :
    M.Runs t z d := ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right h' (by unfold slice; positivity))⟩
end Stage

end
end Typical.Boxes

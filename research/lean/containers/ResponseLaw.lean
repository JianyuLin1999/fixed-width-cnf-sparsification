import TreeSharp

/-!
# Covariance of an increasing cost with failure
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {ι : Type*} {L : ι → Finset V} {D : Finset ι} {σ : Finset ι → Prop}
  {Q : ι → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {α : Type*} {f g : Finset V → ℝ} {A : Finset V → α}

def Only (U : Finset V) (A : Finset V → α) : Prop :=
  ∀ v ∉ U, ∀ X, A (insert v X) = A X

theorem Only.ins (h : Only U A) (v : V) : Only U (fun X => A (insert v X)) := by
  intro w hw X
  dsimp only
  rw [insert_comm]
  exact h w hw _

theorem separate (hd : Disjoint U T) (hf : Only U f) (hg : Only T g)
    (W : Finset V) (a : ℝ) :
    law W a (fun X => f X * g X) = law W a f * law W a g := by
  induction W using Finset.induction_on generalizing f g with
  | empty => simp [law,op]
  | @insert v W hv ih =>
    rw [law_insert hv,law_insert hv,law_insert hv,ih hf hg,ih (hf.ins v) (hg.ins v)]
    by_cases hh : v ∈ U
    · have he : (fun X => g (insert v X)) = g := funext (hg v (disjoint_left.mp hd hh))
      rw [he]
      ring
    have he : (fun X => f (insert v X)) = f := funext (hf v hh)
    rw [he]
    ring

omit [DecidableEq V] in
theorem law_add' (f g : Finset V → ℝ) (a : ℝ) (W : Finset V) :
    law W a (fun X => f X + g X) = law W a f + law W a g := by
  simpa only [one_mul] using law_plus W a 1 f g

omit [DecidableEq V] in
theorem law_sub' (f g : Finset V → ℝ) (a : ℝ) (W : Finset V) :
    law W a (fun X => f X - g X) = law W a f - law W a g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using law_plus W a (-1) f g

/-- Unnormalized reduction in expected cost caused by a test. -/
def saving (W : Finset V) (a : ℝ) (P : Finset V → Prop) (f : Finset V → ℝ) :=
  accept W a P * law W a f - law W a (fun X => testFn P X * f X)

omit [DecidableEq V] in
theorem saving_sum (D : Finset ι) (F : ι → Finset V → ℝ) (W : Finset V)
    (a : ℝ) (P : Finset V → Prop) :
    saving W a P (fun X => ∑ i ∈ D, F i X) = ∑ i ∈ D, saving W a P (F i) := by
  simp only [saving,mul_sum]
  rw [law_sum D F,law_sum D (fun i X => testFn P X * F i X),mul_sum,sum_sub_distrib]

theorem saving_zero (hd : Disjoint U T) (hp : Off U P) (hf : Only T f)
    (W : Finset V) (a : ℝ) : saving W a P f = 0 := by
  have he : Only U (testFn P) := by
    intro v hv X
    simp only [testFn,hp v hv]
  rw [saving,separate hd he hf,accept,sub_self]

omit [DecidableEq V] in
theorem test_reverse (h : ∀ {X Y}, X ⊆ Y → P Y → P X) : Antitone (testFn P) := by
  intro X Y hi
  by_cases hh : P Y
  · simp [testFn,hh,h hi hh]
  · by_cases ht : P X <;> simp [testFn,ht,hh]


end
end Flagship.Containers.Routing

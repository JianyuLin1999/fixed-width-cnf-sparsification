import GateCover

/-!
# Dissociated predicates under the product law
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

def Off (U : Finset V) (P : Finset V → Prop) :=
  ∀ v ∉ U, ∀ X, P (insert v X) = P X

def testFn (P : Finset V → Prop) (X : Finset V) : ℝ := if P X then 1 else 0

def accept (W : Finset V) (a : ℝ) (P : Finset V → Prop) := law W a (testFn P)

theorem accept_insert (hv : v ∉ W) (P : Finset V → Prop) (a : ℝ) :
    accept (insert v W) a P = (1-chance a)*accept W a P +
      chance a * accept W a (fun X => P (insert v X)) :=
  law_insert hv a (testFn P)

theorem Off.extend (h : Off U P) (S : Finset V) :
    Off U (fun X => P (S ∪ X)) := by
  intro v hv X
  dsimp only
  rw [union_insert]
  exact h v hv _

theorem Off.ins (h : Off U P) (v : V) :
    Off U (fun X => P (insert v X)) := by
  intro w hw X
  dsimp only
  rw [insert_comm]
  exact h w hw _

theorem off_mul (hd : Disjoint U T) (hu : Off U P) (ht : Off T Q)
    (W : Finset V) (a : ℝ) :
    accept W a (fun X => P X ∧ Q X) = accept W a P * accept W a Q := by
  induction W using Finset.induction_on generalizing P Q with
  | empty =>
    simp only [accept,law,op,testFn]
    by_cases hp : P ∅ <;> by_cases hq : Q ∅ <;> simp [hp,hq]
  | @insert v W hv ih =>
    rw [accept_insert hv,accept_insert hv,accept_insert hv,ih hu ht,ih (hu.ins v) (ht.ins v)]
    by_cases hh : v ∈ U
    · have he : (fun X => Q (insert v X)) = Q := funext (ht v (disjoint_left.mp hd hh))
      rw [he]
      ring
    have he : (fun X => P (insert v X)) = P := funext (hu v hh)
    rw [he]
    ring

omit [DecidableEq V] in
theorem accept_neg (P : Finset V → Prop) (W : Finset V) (a : ℝ) :
    accept W a (fun X => ¬P X) = 1-accept W a P := by
  unfold accept
  have he : testFn (fun X => ¬P X) = fun X => (1:ℝ) + (-1) * testFn P X := by
    funext X
    by_cases hp : P X <;> simp [testFn,hp]
  rw [he,law_plus _ _ _ (fun _ => 1),law_const]
  ring

theorem off_add (hd : Disjoint U T) (hu : Off U P) (ht : Off T Q)
    (W : Finset V) (a : ℝ) :
    1-accept W a (fun X => P X ∨ Q X) = (1-accept W a P)*(1-accept W a Q) := by
  have hp : Off U (fun X => ¬P X) := fun v hv X => congrArg Not (hu v hv X)
  have hq : Off T (fun X => ¬Q X) := fun v hv X => congrArg Not (ht v hv X)
  rw [←accept_neg,show (fun X => ¬(P X ∨ Q X)) = (fun X => ¬P X ∧ ¬Q X)
    from funext fun _ => propext not_or,off_mul hd hp hq,accept_neg,accept_neg]



end
end Flagship.Containers.Routing

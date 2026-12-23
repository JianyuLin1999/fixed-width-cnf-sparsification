import RoundProductMean
import RoundLinear

/-!
# Minimal hitting sets and the price constraints on a row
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

def meets (H : Graph V) (R : Finset V) := ∀ E ∈ H, ¬Disjoint E R

def minimal (H : Graph V) (R : Finset V) :=
  meets H R ∧ ∀ S ⊆ R, meets H S → S = R

def terms (H : Graph V) (W : Finset V) := W.powerset.filter (minimal H)

def rests (p : V → ℝ) (S : Finset V) := ∏ v ∈ S, (1 - p v)

def feasible (H : Graph V) (p q : V → ℝ) :=
  ∀ E ∈ H, ∀ S ⊆ E, (∑ v ∈ S, q v) ≤ 1 - rests p S

def slack (p q : V → ℝ) (S : Finset V) := (1 - rests p S) - ∑ v ∈ S, q v

def ready (H : Graph V) (W : Finset V) (A : Graph V) :=
  ∀ R ∈ A, R ⊆ W ∧ minimal H R

def majorizes (A : Graph V) (W : Finset V) (b f : Finset V → ℝ) :=
  (∀ Q ⊆ W, 0 ≤ f Q) ∧ ∀ Q ⊆ W, ∀ R ∈ A, R ⊆ Q → b R ≤ f Q

def mass (A : Graph V) (q : V → ℝ) (b : Finset V → ℝ) :=
  ∑ R ∈ A, product q R * b R

omit [DecidableEq V] in
theorem terms_ready (H : Graph V) (W : Finset V) : ready H W (terms H W) := by
  intro R hr
  exact ⟨mem_powerset.mp (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩

omit [DecidableEq V] in
theorem rests_nn (hp : Valid p) (S : Finset V) : 0 ≤ rests p S :=
  prod_nonneg fun v _ => sub_nonneg.mpr (hp v).2

omit [DecidableEq V] in
theorem mono (h : meets H R) (hrs : R ⊆ S) : meets H S :=
  fun E he hd => h E he (hd.mono_right hrs)

end
end Flagship.Containers.Routing.Transversal

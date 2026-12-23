import BlockUniform

/-!
# Factor bounds on disjoint coordinates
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

namespace Stability

/-- A price multiplier already known for terms meeting requirements on
a specified set of coordinates. -/
structure Factor (V : Type*) [DecidableEq V] (k : ℕ) where
  sites : Finset V
  accept : Finset V → Prop
  away : ∀ v ∉ sites, ∀ R, accept R → accept (R.erase v)
  mult : ℝ
  nn : 0 ≤ mult
  bound : ∀ {W : Finset V} {H A : Graph V} {b f : Finset V → ℝ},
    sites ⊆ W → (∀ E ∈ H, E.card ≤ k) → ready H W A →
    (∀ R, 0 ≤ b R) → majorizes A W b f → (∀ R ∈ A, accept R) →
    mult * mass A (fun _ => scalar k) b ≤ mean W (fun _ => 1/2) f

def base (V : Type*) [DecidableEq V] (k : ℕ) : Factor V k where
  sites := ∅
  accept := fun _ => True
  away := fun _ _ _ _ => trivial
  mult := 1
  nn := zero_le_one
  bound := by
    intro W H A b f _ hr ha hb hg _
    rw [one_mul]
    exact domination (fun _ => by norm_num) (fun _ => activity_nn (by norm_num)
      (by norm_num) k) (uniform (by norm_num) hr) ha hb hg

structure Family (V : Type*) [DecidableEq V] (k : ℕ) where
  saved : Factor V k
  ground : Finset V
  rows : Graph V
  sets : Graph V
  reward : Finset V → ℝ
  payoff : Finset V → ℝ
  inside : saved.sites ⊆ ground
  width : ∀ E ∈ rows, E.card ≤ k
  chosen : ready rows ground sets
  pos : ∀ R, 0 ≤ reward R
  major : majorizes sets ground reward payoff
  agree : ∀ R ∈ sets, saved.accept R

namespace Family

variable (T : Family V k)
def free := T.ground \ T.saved.sites

def required (E : Finset V) :=
  E ⊆ T.free ∧ ∀ R ∈ T.sets, ¬Disjoint E R

def total := T.saved.mult * mass T.sets (fun _ => scalar k) T.reward
def value := mean T.ground (fun _ => 1/2) T.payoff
def gap := T.value - T.total

theorem sound : T.total ≤ T.value :=
  T.saved.bound T.inside T.width T.chosen T.pos T.major T.agree

theorem gap_nn : 0 ≤ T.gap := sub_nonneg.mpr T.sound

theorem total_nn : 0 ≤ T.total :=
  mul_nonneg T.saved.nn (sum_nonneg fun R _ => mul_nonneg
    (Rounding.product_nn (fun _ => activity_nn (by norm_num) (by norm_num) k) R) (T.pos R))

end Family
end Stability

end
end Flagship.Containers.Routing.Transversal

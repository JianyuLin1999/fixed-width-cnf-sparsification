import SplitActive
import SplitGridCosts

/-!
# A first failing integer level and its large rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ} {v₀ : V}
variable {f : I → Finset V} {P Q R J : Finset I} {i j k l o : I}

/-- The family beats the benchmark and no restriction losing n units
of price retains at least a 2^(-n) proportion of its labels. -/
structure Failure (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ)
    (J : Finset I) (m : ℕ) : Prop where
  fam : Family W w f T
  size : 2^m < J.card
  cap : left W w f T J < (m:ℝ)+1
  prior : ∀ {n : ℕ}, 0 < n → ∀ {P : Finset I}, P ⊆ J → P.Nonempty →
    left W w f T P ≤ left W w f T J - (n:ℝ) → 2^n * P.card < J.card

theorem Failure.many (a : Failure W w f T J m) : (2:ℝ)^m < J.card := by
  exact_mod_cast a.size

theorem Failure.labels (a : Failure W w f T J m) : 0 < (J.card:ℝ) :=
  lt_trans (by positivity) a.many

def large (W : Finset V) (f : I → Finset V) (J : Finset I) :=
  (living W f J).filter fun v => 5*(J.card:ℝ) < 12*(omissions f J v).card

def largeOpp (W : Finset V) (f : I → Finset V) (J P : Finset I) :=
  large W f J ∩ pool W f J P

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import SplitWidthFailure

/-!
# Omission frequencies and contributions of minor rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

def freq (f : I → Finset V) (J : Finset I) (v : V) : ℝ :=
  ((omissions f J v).card:ℝ)/J.card

def minor (W : Finset V) (f : I → Finset V) (J : Finset I) :=
  living W f J \ large W f J

def feed (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (J : Finset I) (v : V) : ℝ :=
  ∑ u ∈ minor W f J ∩ pool W f J (omissions f J v), w u * freq f J u

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

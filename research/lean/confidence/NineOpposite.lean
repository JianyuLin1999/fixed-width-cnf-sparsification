import NineFast

/-!
# Certificate for the opposite configuration
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
open Rule

def oppositeTable : Rules :=
  [Rule.budget 2 {4,5},
   Rule.budget 2 {6,7},
   Rule.link 2 {0,1,2,3} 8,
   Rule.link 1 {4,5,6,7} 0,
   Rule.link 1 {4,5,6,7} 1,
   Rule.link 1 {4,5,6,7} 2,
   Rule.link 1 {4,5,6,7} 3,
   Rule.link 2 {4,5,6,7} 8,
   Rule.link 2 {4,5,8} 7,
   Rule.link 2 {6,7,8} 4]

set_option maxHeartbeats 600000 in
theorem opposite_check : Checks oppositeTable
    [{0,1,2,3},{4,5,6,7},{4,5,8},{6,7,8}] [{4,6,8},{5,6,8},{4,7,8},{5,7,8}] := by
  apply via_codes <;> decide +kernel

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

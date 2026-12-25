import NineFast

/-!
# Certificate for the fork configuration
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

def forkTable : Rules :=
  [refund 1 0,
   refund 1 1,
   refund 1 2,
   refund 1 3,
   refund 2 4,
   Rule.budget 2 {5},
   Rule.budget 2 {6},
   Rule.budget 2 {7},
   Rule.budget 4 {8},
   Rule.budget 1 {0,1,2},
   Rule.budget 1 {0,1,3},
   Rule.budget 1 {0,2,3},
   Rule.budget 1 {1,2,3},
   Rule.link 4 {0,1,2,3} 4,
   Rule.link 1 {6,7,8} 0,
   Rule.link 1 {6,7,8} 1,
   Rule.link 1 {6,7,8} 2,
   Rule.link 1 {6,7,8} 3,
   Rule.link 2 {6,7,8} 4,
   Rule.link 2 {6,7,8} 5,
   Rule.link 4 {5,7,8} 6,
   Rule.link 1 {5,6,8} 0,
   Rule.link 1 {5,6,8} 1,
   Rule.link 1 {5,6,8} 2,
   Rule.link 1 {5,6,8} 3,
   Rule.link 2 {5,6,8} 4,
   Rule.link 2 {5,6,8} 7]

set_option maxHeartbeats 600000 in
theorem fork_check : Checks forkTable
    [{0,1,2,3},{6,7,8},{5,7,8},{5,6,8}] [] := by
  apply via_codes <;> decide +kernel

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

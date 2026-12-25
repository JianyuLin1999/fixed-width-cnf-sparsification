import NinePatterns
import NineFork
import NineCycle
import NineChain
import NineCross

/-!
# Four configurations determined by positive profiles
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
theorem System.forbid_fork (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{5,6,8}]
      [] :=
  h.forbid fork_check (by decide +kernel)

theorem System.forbid_cycle (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,7,8}]
      [] :=
  h.forbid cycle_check (by decide +kernel)

theorem System.forbid_chain (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{4,5,6,7},{4,5,8},{6,7,8},{4,6,8}]
      [] :=
  h.forbid chain_check (by decide +kernel)

theorem System.forbid_cross (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{0,1,7,8}]
      [] :=
  h.forbid cross_check (by decide +kernel)

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

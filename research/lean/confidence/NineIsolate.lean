import NineMatching

/-!
# An isolated point among the four labels of a second block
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
set_option maxHeartbeats 850000 in
theorem System.isolate (h : System H W w T f) (ha : Occurs f {0,1,2,3}) :
    (¬ Occurs f {4,5,8} ∧ ¬ Occurs f {4,6,8} ∧ ¬ Occurs f {4,7,8}) ∨
    (¬ Occurs f {4,5,8} ∧ ¬ Occurs f {5,6,8} ∧ ¬ Occurs f {5,7,8}) ∨
    (¬ Occurs f {4,6,8} ∧ ¬ Occurs f {5,6,8} ∧ ¬ Occurs f {6,7,8}) ∨
    (¬ Occurs f {4,7,8} ∧ ¬ Occurs f {5,7,8} ∧ ¬ Occurs f {6,7,8}) := by
  have M := h.forbid_matching
  have C := h.forbid_cycle
  have m0 : Forbidden f [{0,1,2,3},{5,7,8},{4,6,8}] [] :=
    h.permute System.forbid_matching ![0,1,2,3,4,6,5,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Forbidden f [{0,1,2,3},{5,6,8},{4,7,8}] [] :=
    h.permute System.forbid_matching ![0,1,2,3,4,7,5,6,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c0 : Forbidden f [{0,1,2,3},{4,7,8},{4,6,8},{4,5,8}] [] :=
    h.permute System.forbid_cycle ![0,1,2,3,5,6,7,4,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c1 : Forbidden f [{0,1,2,3},{5,7,8},{5,6,8},{4,5,8}] [] :=
    h.permute System.forbid_cycle ![0,1,2,3,4,6,7,5,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 : Forbidden f [{0,1,2,3},{6,7,8},{5,6,8},{4,6,8}] [] :=
    h.permute System.forbid_cycle ![0,1,2,3,4,5,7,6,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha] at C M m0 m1 c0 c1 c2
  grind only

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

import NineGlue
import NineOptions

/-!
# The complementary pairs of triples intersect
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
set_option maxHeartbeats 800000 in
theorem System.forbid_matching (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8},{4,5,8}] [] := by
  have D := h.forbid_double
  have p0 : Forbidden f [{0,1,2,3},{4,5,8},{4,5,6},{6,7,8}] [] :=
    h.permute System.forbid_v ![0,1,2,3,7,6,8,4,5]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 : Forbidden f [{0,1,2,3},{4,5,8},{4,5,7},{6,7,8}] [] :=
    h.permute System.forbid_v ![0,1,2,3,6,7,8,4,5]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 : Forbidden f [{0,1,2,3},{6,7,8},{4,6,7},{4,5,8}] [] :=
    h.permute System.forbid_v ![0,1,2,3,5,4,8,6,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 : Forbidden f [{0,1,2,3},{6,7,8},{5,6,7},{4,5,8}] [] :=
    h.permute System.forbid_v ![0,1,2,3,4,5,8,6,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden] at D p0 p1 p2 p3 ⊢
  intro ha hx hy
  rcases h.options ha with hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact D ha hz hy hx
  · exact (show ¬ (({4,5,8} : Set9) ∩ {4,5,6,8}).card ≤ 2 by decide +kernel)
      (h.pair hy hz (by decide +kernel))
  · exact (show ¬ (({4,5,8} : Set9) ∩ {4,5,7,8}).card ≤ 2 by decide +kernel)
      (h.pair hy hz (by decide +kernel))
  · exact (show ¬ (({6,7,8} : Set9) ∩ {4,6,7,8}).card ≤ 2 by decide +kernel)
      (h.pair hx hz (by decide +kernel))
  · exact (show ¬ (({6,7,8} : Set9) ∩ {5,6,7,8}).card ≤ 2 by decide +kernel)
      (h.pair hx hz (by decide +kernel))
  · exact p0 ha hy hz hx
  · exact p1 ha hy hz hx
  · exact p2 ha hx hz hy
  · exact p3 ha hx hz hy

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

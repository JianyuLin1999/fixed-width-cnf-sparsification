import NineIsolate

/-!
# Each side admits an isolated point, contradicting the two-block rule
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
set_option maxHeartbeats 780000 in
theorem System.forbid_half (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{4,5,6,7}] [{0,3,8},{1,3,8},{2,3,8}] := by
  intro hu hv
  simp at hu hv
  obtain ⟨ha,hb⟩ := hu
  obtain ⟨a,b,c⟩ := hv
  have hi := h.isolate ha
  have S := h.forbid_side
  have s0 : Forbidden f [{0,1,2,3},{4,5,6,7}] [{0,3,8},{1,3,8},{2,3,8},{4,5,8},{4,6,8},{4,7,8}] :=
    h.permute System.forbid_side ![0,1,2,3,5,6,7,4,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s1 : Forbidden f [{0,1,2,3},{4,5,6,7}] [{0,3,8},{1,3,8},{2,3,8},{4,5,8},{5,6,8},{5,7,8}] :=
    h.permute System.forbid_side ![0,1,2,3,4,6,7,5,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s2 : Forbidden f [{0,1,2,3},{4,5,6,7}] [{0,3,8},{1,3,8},{2,3,8},{4,6,8},{5,6,8},{6,7,8}] :=
    h.permute System.forbid_side ![0,1,2,3,4,5,7,6,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha,hb,a,b,c] at S s0 s1 s2
  grind only

set_option maxHeartbeats 780000 in
theorem System.forbid_pair (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{4,5,6,7}] [] := by
  simp [Forbidden]
  intro ha hb
  have hi := h.isolate ha
  have s0 : Forbidden f [{4,5,6,7},{0,1,2,3}] [{4,5,8},{4,6,8},{4,7,8}] :=
    h.permute System.forbid_half ![5,6,7,4,0,1,2,3,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s1 : Forbidden f [{4,5,6,7},{0,1,2,3}] [{4,5,8},{5,6,8},{5,7,8}] :=
    h.permute System.forbid_half ![4,6,7,5,0,1,2,3,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s2 : Forbidden f [{4,5,6,7},{0,1,2,3}] [{4,6,8},{5,6,8},{6,7,8}] :=
    h.permute System.forbid_half ![4,5,7,6,0,1,2,3,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : Forbidden f [{4,5,6,7},{0,1,2,3}] [{4,7,8},{5,7,8},{6,7,8}] :=
    h.permute System.forbid_half ![4,5,6,7,0,1,2,3,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha,hb] at s0 s1 s2 s3
  grind only

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

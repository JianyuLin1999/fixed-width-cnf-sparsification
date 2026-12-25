import NinePath

/-!
# Eliminating a disjoint edge and a two-edge path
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
set_option maxHeartbeats 750000 in
theorem System.forbid_v (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6}] [] := by
  have S := h.forbid_split
  have Y := h.forbid_cycle
  have P := h.forbid_path
  have p0 : Forbidden f [{0,1,2,3},{5,7,8},{6,7,8},{4,5,6},{4,5,7}] [] :=
    h.permute System.forbid_path ![0,1,2,3,4,6,5,8,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 : Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{4,6,7}] [] :=
    h.permute System.forbid_path ![0,1,2,3,4,5,6,8,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 : Forbidden f [{0,1,2,3},{5,7,8},{6,7,8},{4,5,6},{4,5,8}] [] :=
    h.permute System.forbid_path ![0,1,2,3,4,6,5,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden] at S Y P p0 p1 p2 ⊢
  intro ha hx hy hz
  obtain ⟨a,b,c,d,e,g⟩ := h.no_cross ha hx hy hz
  exact Y ha hx hy (S ha hx hy hz (p0 ha hy hx hz) (p1 ha hx hy hz)
    (p2 ha hy hx hz) (P ha hx hy hz) a b c d e g)

set_option maxHeartbeats 750000 in
theorem System.forbid_double (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{4,5,6,7},{4,5,8},{6,7,8}] [] := by
  have D := h.forbid_opposite
  have C := h.forbid_chain
  have c0 : Forbidden f [{0,1,2,3},{4,5,6,7},{4,5,8},{6,7,8},{5,6,8}] [] :=
    h.permute System.forbid_chain ![0,1,2,3,5,4,6,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c1 : Forbidden f [{0,1,2,3},{4,5,6,7},{4,5,8},{6,7,8},{4,7,8}] [] :=
    h.permute System.forbid_chain ![0,1,2,3,4,5,7,6,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 : Forbidden f [{0,1,2,3},{4,5,6,7},{4,5,8},{6,7,8},{5,7,8}] [] :=
    h.permute System.forbid_chain ![0,1,2,3,5,4,7,6,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden] at D C c0 c1 c2 ⊢
  intro ha hb hx hy
  exact c2 ha hb hx hy (D ha hb hx hy (C ha hb hx hy) (c0 ha hb hx hy) (c1 ha hb hx hy))

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

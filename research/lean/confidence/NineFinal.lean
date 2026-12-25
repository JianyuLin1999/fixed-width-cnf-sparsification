import NinePartner
import NinePair

/-!
# No nine pure optima below price four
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
theorem System.no_four (h : System H W w T f) (ha : Occurs f {0,1,2,3}) : False := by
  have hi := h.partner ha
  have S := h.forbid_pair
  have s0 : Forbidden f [{0,1,2,3},{4,5,6,8}] [] :=
    h.permute System.forbid_pair ![0,1,2,3,4,5,6,8,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s1 : Forbidden f [{0,1,2,3},{4,5,7,8}] [] :=
    h.permute System.forbid_pair ![0,1,2,3,4,5,7,8,6]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s2 : Forbidden f [{0,1,2,3},{4,6,7,8}] [] :=
    h.permute System.forbid_pair ![0,1,2,3,4,6,7,8,5]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have s3 : Forbidden f [{0,1,2,3},{5,6,7,8}] [] :=
    h.permute System.forbid_pair ![0,1,2,3,5,6,7,8,4]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha] at S s0 s1 s2 s3
  simp [S,s0,s1,s2,s3] at hi

theorem System.impossible (h : System H W w T f) : False := by
  obtain ⟨R,hr,hc⟩ := h.four
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq ({0,1,2,3}:Set9) R (by rw [hc]; decide)
  apply (h.rename e).no_four
  rw [map_eq_image] at he
  change ({0,1,2,3}:Set9).image e = R at he
  rw [occurs_move,he]
  exact hr

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

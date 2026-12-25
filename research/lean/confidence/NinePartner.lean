import NineAdjacent

/-!
# A second four-set disjoint from the first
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
theorem System.forbid_triple (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8}] [{4,5,6,7},{4,5,6,8},{4,5,7,8},{4,6,7,8},{5,6,7,8}] := by
  intro hs hn
  simp at hs hn
  obtain ⟨ha,hx⟩ := hs
  obtain ⟨a,b,c,d,e⟩ := hn
  have p0 : Forbidden f [{0,1,2,3},{6,7,8},{4,5,6}] [] :=
    h.permute System.forbid_matching ![0,1,2,3,4,5,7,8,6]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 : Forbidden f [{0,1,2,3},{6,7,8},{4,5,7}] [] :=
    h.permute System.forbid_matching ![0,1,2,3,4,5,6,8,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 : Forbidden f [{0,1,2,3},{6,7,8},{4,6,7}] [{4,5,6,8},{4,5,7,8},{4,5,6,7},{5,6,7,8},{4,6,7,8}] :=
    h.permute System.forbid_adjacent ![0,1,2,3,5,4,8,6,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 : Forbidden f [{0,1,2,3},{6,7,8},{5,6,7}] [{4,5,6,8},{4,5,7,8},{4,5,6,7},{4,6,7,8},{5,6,7,8}] :=
    h.permute System.forbid_adjacent ![0,1,2,3,4,5,8,6,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha,hx,a,b,c,d,e] at p0 p1 p2 p3
  have hh := h.options ha
  simp [a,b,c,d,e,p0,p1,p2,p3] at hh

set_option maxHeartbeats 850000 in
theorem System.partner (h : System H W w T f) (ha : Occurs f {0,1,2,3}) :
    Occurs f {4,5,6,7} ∨
      Occurs f {4,5,6,8} ∨
      Occurs f {4,5,7,8} ∨
      Occurs f {4,6,7,8} ∨
      Occurs f {5,6,7,8} := by
  by_contra! bad
  obtain ⟨a,b,c,d,e⟩ := bad
  have p0 : Forbidden f [{0,1,2,3},{4,5,6}] [{4,5,7,8},{4,6,7,8},{5,6,7,8},{4,5,6,7},{4,5,6,8}] :=
    h.permute System.forbid_triple ![0,1,2,3,7,8,4,5,6]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p1 : Forbidden f [{0,1,2,3},{4,5,7}] [{4,5,6,8},{4,6,7,8},{5,6,7,8},{4,5,6,7},{4,5,7,8}] :=
    h.permute System.forbid_triple ![0,1,2,3,6,8,4,5,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 : Forbidden f [{0,1,2,3},{4,6,7}] [{4,5,6,8},{4,5,7,8},{5,6,7,8},{4,5,6,7},{4,6,7,8}] :=
    h.permute System.forbid_triple ![0,1,2,3,5,8,4,6,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 : Forbidden f [{0,1,2,3},{5,6,7}] [{4,5,6,8},{4,5,7,8},{4,6,7,8},{4,5,6,7},{5,6,7,8}] :=
    h.permute System.forbid_triple ![0,1,2,3,4,8,5,6,7]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha,a,b,c,d,e] at p0 p1 p2 p3
  have hh := h.options ha
  simp [a,b,c,d,e,p0,p1,p2,p3] at hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

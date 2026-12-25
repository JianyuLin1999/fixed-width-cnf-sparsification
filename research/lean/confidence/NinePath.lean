import NineFurther

/-!
# Eliminating the possible crossing pairs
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
theorem System.no_cross (h : System H W w T f)
    (ha : Occurs f {0,1,2,3}) (hx : Occurs f {6,7,8})
    (hy : Occurs f {5,7,8}) (hz : Occurs f {4,5,6}) :
    ¬ Occurs f {0,1,7,8} ∧ ¬ Occurs f {0,2,7,8} ∧ ¬ Occurs f {1,2,7,8} ∧
    ¬ Occurs f {0,3,7,8} ∧ ¬ Occurs f {1,3,7,8} ∧ ¬ Occurs f {2,3,7,8} := by
  have C := h.forbid_cross
  have c0 : Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{0,2,7,8}] [] :=
    h.permute System.forbid_cross ![0,2,1,3,4,5,6,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c1 : Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{1,2,7,8}] [] :=
    h.permute System.forbid_cross ![1,2,0,3,4,5,6,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c2 : Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{0,3,7,8}] [] :=
    h.permute System.forbid_cross ![0,3,1,2,4,5,6,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c3 : Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{1,3,7,8}] [] :=
    h.permute System.forbid_cross ![1,3,0,2,4,5,6,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  have c4 : Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{2,3,7,8}] [] :=
    h.permute System.forbid_cross ![2,3,0,1,4,5,6,7,8]
      (by unfold Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
  simp [Forbidden,ha,hx,hy,hz] at C c0 c1 c2 c3 c4
  exact ⟨C,c0,c1,c2,c3,c4⟩

theorem System.forbid_path (h : System H W w T f) :
    Forbidden f [{0,1,2,3},{6,7,8},{5,7,8},{4,5,6},{4,6,8}] [] := by
  have L := h.forbid_link
  simp [Forbidden] at L ⊢
  intro ha hx hy hz hu
  obtain ⟨a,b,c,d,e,g⟩ := h.no_cross ha hx hy hz
  exact g (L ha hx hy hz hu a b c d e)

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine

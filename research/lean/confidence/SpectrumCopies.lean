import SpectrumRows

/-!
# The probability law for induced systems on selected copies
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

open Half
variable {Z : Finset (V × Fin m)}

theorem row_law (Z : Finset (V × Fin m)) (W : Finset V) (q t : ℝ)
    (f : Finset V → ℝ) :
    mean (cut Z W) (fun _ => q) t (fun X => f (downstairs X)) =
      mean W (quote q Z) t f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [cut,mean,Profile.line,downstairs]
  | @insert v W hv ih =>
    have hd : Disjoint (cut Z W) (cut Z {v}) := by
      rw [disjoint_left]
      intro p hx hy
      have he : p.1 = v := mem_singleton.mp (mem_filter.mp hy).2
      exact hv (he ▸ (mem_filter.mp hx).2)
    have he : cut Z (insert v W) = cut Z W ∪ cut Z {v} := by
      ext p; simp [cut]; tauto
    rw [he,Profile.blocks hd,insert_mean hv]
    simp_rw [new_row]
    rw [Profile.linear,ih,ih (fun X => f (insert v X))]

variable [Fintype V]

theorem quote_law (hm : 0 < m) (H : Graph V) (Z : Finset (V × Fin m)) (q t : ℝ) :
    survive (induced (blow H m) Z) Z (fun _ => q) t =
      survive H univ (quote q Z) t := by
  unfold survive
  rw [←row_law]
  have hz : cut Z univ = Z := by ext; simp [cut]
  rw [hz]
  refine Profile.same ?_ _ _
  intro X hx
  have he : Legal (induced (blow H m) Z) X ↔ Legal (blow H m) X := by
    constructor
    · exact fun h E he hs => h E (mem_filter.mpr ⟨he,hs.trans hx⟩) hs
    exact fun h E he => h E (mem_filter.mp he).1
  simp only [okay,he,blow_legal _ hm]

end
end Flagship.Containers.Routing.Precision.Spectrum

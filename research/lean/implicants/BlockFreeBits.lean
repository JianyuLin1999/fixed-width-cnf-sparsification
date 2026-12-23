import BlockSilence
import BlockRigid

/-!
# Factoring the cost of one falsified clause
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability
variable {L K : Graph (Lit V)} {P₀ Q₀ E₀ F₀ R₀ : Finset (Lit V)} {l₀ : Lit V}

theorem fair_turn (hv : v ∈ W) (f : Finset V → ℝ) :
    mean W (fun _ => 1/2) f = 1/2 * mean (W.erase v) (fun _ => 1/2)
      (fun Y => f Y + f (insert v Y)) := by
  rw [expose_erase hv,Rounding.both]
  ring

theorem fresh_half (hv : v ∈ W) (h : unseen L v) (hh : ∀ l ∈ E₀, l.1 ≠ v) (s : Bool) :
    mean W (fun _ => 1/2) (dark L (insert (v,s) E₀)) =
      1/2 * mean W (fun _ => 1/2) (dark L E₀) := by
  rw [fair_turn hv (dark L (insert (v,s) E₀)),fair_turn hv (dark L E₀)]
  congr 1
  rw [←Rounding.times]
  refine sum_congr rfl fun Y hy => ?_
  have hn : v ∉ Y := fun h => notMem_erase _ _ (mem_powerset.mp hy h)
  dsimp only
  rw [dark_cases h hh hn,dark_fixed h hh]
  ring

theorem fresh_vars {s : Bool} (hc : coherent (insert (v,s) E₀)) (hn : (v,s) ∉ E₀) :
    ∀ l ∈ E₀, l.1 ≠ v := by
  rintro ⟨u,t⟩ hu h
  change u = v at h
  subst u
  have hm : (v,t) ∈ insert (v,s) E₀ := mem_insert_of_mem hu
  have ht := flip_absent hc (mem_insert_self ..)
  cases s <;> cases t <;> simp_all [negLit]

theorem fresh_probability (hc : coherent E₀) (hw : E₀ ⊆ literals W)
    (ha : ∀ F ∈ L, apartVars E₀ F) :
    mean W (fun _ => 1/2) (dark L E₀) =
      (1/2:ℝ)^E₀.card * probSat L W (fun _ => 1/2) := by
  induction E₀ using Finset.induction_on with
  | empty => simp [mean,dark,silent,probSat]
  | @insert l E hl ih =>
    rcases l with ⟨v,s⟩
    have hv : v ∈ W := (allowed W (v,s)).mp (hw (mem_insert_self ..))
    have hu : unseen L v := fun F hf m hm => Ne.symm (ha F hf _ (mem_insert_self ..) m hm)
    have he : coherent E := fun u h₁ h₂ => hc u (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)
    rw [fresh_half hv hu (fresh_vars hc hl),ih he ((subset_insert ..).trans hw)
      (fun F hf m hm => ha F hf m (mem_insert_of_mem hm)),card_insert_of_notMem hl,pow_succ]
    ring

end Stability

end
end Flagship.Containers.Routing.Transversal

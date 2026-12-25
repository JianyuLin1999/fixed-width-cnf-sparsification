import JumpDeck

/-!
# One new optimum and a right plateau in every rank above two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
theorem no_second (hm : 2 ≤ m) (hn : Feasible (m+1) (1+1/(m:ℝ)) (m+3)) :
    False := by
  obtain ⟨W,H,w,C,hw,hr,hc,hi,hp⟩ := one_system hn
  let L := (univ : Finset (Fin (m+3)))
  have hk : L.card = m+3 := by simp [L]
  refine obstruction (e:=fun i j => 0 < mass w (C i ∩ C j))
    (L:=L) (by omega) ?_
  intro i hi'
  have he : (L.erase i).card = m+1+1 := by rw [card_erase_of_mem hi',hk]; omega
  obtain ⟨o,ho,_,hs⟩ := star hw (by omega) he hr hc hi (fun j _ => hp j)
    (fraction (by omega)).le (fraction_lt hm)
  exact ⟨o,hs.hub ho (lt_add_of_pos_right _ (by positivity))⟩

theorem value (hm : 2 ≤ m) : index (m+1) (1+1/(m:ℝ)) = m+2 := by
  refine le_antisymm ?_ (extra (by omega))
  by_contra! h
  exact no_second hm ((criterion (by omega) (by positivity) (n:=m+2)).mp h)

theorem second_plateau (hm : 2 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T, 1+1/(m:ℝ) ≤ T → T ≤ 1+1/(m:ℝ)+δ →
      index (m+1) T = m+2 := by
  obtain ⟨δ,hδ,h⟩ := right_interval (by omega : 1 ≤ m+1)
    (show 0 ≤ 1+1/(m:ℝ) by positivity)
  exact ⟨δ,hδ,fun T ht hu => (h T ht hu).trans (value hm)⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset

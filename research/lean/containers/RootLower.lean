import RootPlant

/-!
# Removing the common vertex in an arbitrary proposed cover
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

omit [DecidableEq V] in
theorem pay_atom (hq : 0 ≤ q) (hg : {v} ∈ G) : q ≤ bill q G := by
  rw [bill_sum]
  simpa using single_le_sum (f:=fun E : Finset V => q^E.card)
    (fun _ _ => by positivity) hg

theorem drop (hq : 0 ≤ q) (hu : q ≤ 1) (G : Graph V) (v : V) :
    q * bill q (spokes G v) ≤ bill q G := by
  rw [bill_sum,bill_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_image_le_of_nonneg (g:=fun E : Finset V => E.erase v)
      (f:=fun E => q^E.card) (s:=G) fun _ _ => by positivity) hq)
  rw [mul_sum]
  refine sum_le_sum fun E _ => ?_
  rw [←pow_succ']
  apply pow_le_pow_of_le_one hq hu
  by_cases h : v ∈ E
  · rw [card_erase_of_mem h]; omega
  · rw [erase_eq_of_notMem h]; omega

theorem plant_heavy (h : Heavy q 1 H) (hq : 0 ≤ q) (hu : q ≤ 1) (v : V) :
    Heavy q q (plant v H) := by
  intro G hg
  by_cases h₀ : {v} ∈ G
  · exact pay_atom hq h₀
  have hl {F : Finset V} (E : Finset V) (hs : E ⊆ insert v F) : E.erase v ⊆ F := by
    intro w hw
    obtain ⟨hn,hw⟩ := mem_erase.mp hw
    exact (mem_insert.mp (hs hw)).resolve_left hn
  have he : Covers (spokes G v) H := by
    constructor
    · intro E he
      obtain ⟨D,hd,hs⟩ := hg.1 _ (mem_image_of_mem (fun E => insert v E) he)
      exact ⟨D.erase v,mem_image_of_mem _ hd,hl _ hs⟩
    intro D hdm
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hdm
    obtain ⟨hn,T,ht,hs⟩ := hg.2 D hd
    obtain ⟨E,he,rfl⟩ := mem_image.mp ht
    refine ⟨nonempty_iff_ne_empty.mpr ?_,E,he,hl _ hs⟩
    intro hh
    have hx := ((erase_eq_empty_iff ..).mp hh).resolve_left hn.ne_empty
    exact h₀ (hx ▸ hd)
  exact (le_mul_of_one_le_right hq (h _ he)).trans (drop hq hu _ _)

end Shadow

end
end Flagship.Containers.Routing

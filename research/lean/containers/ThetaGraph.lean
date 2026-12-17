import GateConsequences

/-!
# A seven-vertex graph testing the instantaneous comparison
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


namespace Seven

abbrev site := Fin 7

def world : Finset site := univ

/-- Three paths of lengths two, three and three. The forbidden graph is the complement. -/
def allowed : Graph site :=
  {{0,2},{2,1},{0,3},{3,4},{4,1},{0,5},{5,6},{6,1}}

def net : Graph site := world.powersetCard 2 \ allowed

def valid : Graph site := insert ∅ (world.powersetCard 1 ∪ allowed)

theorem net_rank : ranked net world 2 := by
  intro E he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
  exact ⟨card_pos.mp (by omega),hs,hc.le⟩

theorem seven : world.card = 7 := by decide

set_option maxRecDepth 8192 in
theorem pairs : allowed.card = 8 ∧ ∀ X ∈ allowed, X.card = 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem sample3 : ∀ X ∈ world.powersetCard 3, 1 ≤ (induced net X).card := by
  unfold world net induced allowed
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem sample4 : ∀ X ∈ world.powersetCard 4, 3 ≤ (induced net X).card := by
  unfold world net induced allowed
  decide +kernel

theorem small {X : Finset site} (h : Legal net X) : X.card ≤ 2 := by
  by_contra! ht
  obtain ⟨Y,_,hy,hc⟩ := exists_subsuperset_card_eq (empty_subset X)
    (by simp : (∅ : Finset site).card ≤ 3) ht
  obtain ⟨E,he⟩ := card_pos.mp (sample3 Y (mem_powersetCard.mpr ⟨subset_univ _,hc⟩))
  exact h _ (mem_filter.mp he).1 ((mem_filter.mp he).2.trans hy)

theorem character {X : Finset site} : Legal net X ↔ X ∈ valid := by
  simp only [valid,mem_insert,mem_union,mem_powersetCard,world,subset_univ,true_and]
  constructor
  · intro h
    rcases eq_empty_or_nonempty X with hh | hh
    · exact Or.inl hh
    have hh' := card_pos.mpr hh
    have hm := small h
    right
    rcases eq_or_lt_of_le hm with ht | ht
    · right
      exact by_contradiction fun he => h X (mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,ht⟩,he⟩) Subset.rfl
    exact Or.inl (by omega)
  intro h E he hs
  obtain ⟨hh,hn⟩ := mem_sdiff.mp he
  have he' := (mem_powersetCard.mp hh).2
  have hc := card_le_card hs
  rcases h with h | h | h
  · rw [h,card_empty] at hc
    omega
  · omega
  · have heq := eq_of_subset_of_card_le hs (le_of_eq ((pairs.2 _ h).trans he'.symm))
    exact hn (heq.symm ▸ h)

end Seven


end
end Flagship.Containers.Routing

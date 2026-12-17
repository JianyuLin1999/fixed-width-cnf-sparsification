import CrossMaps

/-!
# Degeneracy of an ordinary graph on each edge is sufficient
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


def Degenerate (H : Graph V) (d : ℕ) : Prop :=
  ∀ C ∈ H, ∀ S ⊆ C, S.Nonempty →
    ∃ v ∈ S, (S.filter (fun u => Clash H {v,u})).card ≤ d

theorem Clash.down (h : Clash H S) (ht : T ⊆ S) (h2 : 1 < T.card) : Clash H T := by
  obtain ⟨_,E,he,F,hf,G,hg,h1,h⟩ := h
  exact ⟨h2,E,he,F,hf,G,hg,ht.trans h1,h⟩

def Lists (H : Graph V) (C : Finset V) (d : ℕ) : Prop :=
  ∃ L : V → Finset V, (∀ v, (L v).card ≤ d) ∧
    ∀ S, S ⊆ C → Clash H S → ∃ v ∈ S, S.erase v ⊆ L v

theorem lists_of (hh : Degenerate H d) (hc : E ∈ H) (hs : U ⊆ E) : Lists H U d := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with he|he
    · subst U
      refine ⟨fun _ => ∅,by simp,fun S h h' => ?_⟩
      rw [subset_empty.mp h] at h'
      exact False.elim (by have := h'.1; simp at this)
    obtain ⟨v,hv,h⟩ := hh E hc U hs he
    obtain ⟨L,hl,ha⟩ := ih (U.erase v) (erase_ssubset hv) ((erase_subset ..).trans hs)
    refine ⟨fun w => if w = v then U.filter (fun u => Clash H {v,u}) else L w,?_,?_⟩
    · intro w; dsimp only; split; exact h; exact hl w
    intro S hS hs'
    by_cases hv' : v ∈ S
    · refine ⟨v,hv',?_⟩
      simp only [if_pos]
      intro u hu
      obtain ⟨hne,hm⟩ := mem_erase.mp hu
      refine mem_filter.mpr ⟨hS hm,hs'.down ?_ ?_⟩
      · exact insert_subset hv' (singleton_subset_iff.mpr hm)
      · simp [hne.symm]
    · obtain ⟨w,hw,hw'⟩ := ha S (subset_erase.mpr ⟨hS,hv'⟩) hs'
      exact ⟨w,hw,by dsimp only; rw [if_neg (show w ≠ v from fun he => hv' (he ▸ hw))]; exact hw'⟩

theorem Degenerate.sparse (h : Degenerate H d) : Sparse H d :=
  fun _ hc => lists_of h hc Subset.rfl

theorem of_chain (h : ChainOnEdges H) : Sparse H 0 := by
  intro C _
  refine ⟨fun _ => ∅,by simp,?_⟩
  intro S _ h'
  obtain ⟨hs,E,he,F,hf,G,hg,h1,h2,h3⟩ := h'
  exact (h3 (h E he F hf G hg (hs.trans_le (card_le_card h1)) h2)).elim

theorem degree_bound (h : ∀ C ∈ H, C.card ≤ d+1) : Sparse H d := by
  intro C hc
  refine ⟨fun v => if v ∈ C then C.erase v else ∅,?_,?_⟩
  · intro v
    dsimp only
    split
    · rw [card_erase_of_mem (by assumption)]
      exact Nat.sub_le_iff_le_add.mpr (h C hc)
    · simp
  intro S hS hs
  obtain ⟨v,hv⟩ := card_pos.mp (lt_trans Nat.one_pos hs.1)
  refine ⟨v,hv,?_⟩
  dsimp only
  rw [if_pos (hS hv)]
  exact erase_subset_erase _ hS

def four : Graph (Fin 4) :=
  {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}

theorem strict : Sparse four 2 ∧ ¬ Exposed four := by
  refine ⟨degree_bound (by unfold four; decide),?_⟩
  intro h
  have he : ({0,1,2} : Finset (Fin 4)) ∈ four := by unfold four; decide
  have hx : Legal four {3} := by unfold Legal four; decide
  have hn : ¬∃ v ∈ ({0,1,2} : Finset (Fin 4)),
      ¬Legal four (insert v {3}) ∨ Legal four ({3} ∪ ({0,1,2} : Finset (Fin 4)).erase v) :=
    by unfold Legal four; decide
  exact hn (h _ hx _ he)

end
end Flagship.Containers.Routing.Cross

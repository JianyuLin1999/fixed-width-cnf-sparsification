import SupplyMaps

/-!
# Active edges under an ambient independence constraint
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P T J : Finset V}


def safe (H : Graph V) (X F : Finset V) (s : ℕ) : Prop :=
  ∀ U ⊆ F, U.card ≤ s → Legal H (X ∪ U)

def delayed (H A : Graph V) (X : Finset V) (s : ℕ) : Graph V :=
  (live A X).filter fun F => safe H X F s

def advance (H A : Graph V) (X : Finset V) (s : ℕ) : Graph V :=
  (live H X).filter fun U => U.card ≤ s ∧ ∃ F ∈ live A X, U ⊆ F

theorem cover_move (hx : Legal H X) (ha : A ⊆ H) :
    Covers (delayed H A X s ∪ advance H A X s) A := by
  have up : ∀ F ∈ live A X, ∃ E ∈ A, F ⊆ E := by
    intro F hf
    obtain ⟨E,he,rfl⟩ := (lives hf).1
    exact ⟨E,he,sdiff_subset⟩
  constructor
  · intro E he
    obtain ⟨F,hf,hu⟩ := trim_cover (tails A X) (E \ X)
      (is_tail.mpr ⟨⟨_,he,rfl⟩,sdiff_nonempty.mpr (hx E (ha he))⟩)
    by_cases hs : safe H X F s
    · exact ⟨F,mem_union_left _ (mem_filter.mpr ⟨hf,hs⟩),hu.trans sdiff_subset⟩
    unfold safe Legal at hs
    push Not at hs
    obtain ⟨U,hU,hk,D,hd,hD⟩ := hs
    obtain ⟨Z,hz,hz'⟩ := trim_cover (tails H X) (D \ X)
      (is_tail.mpr ⟨⟨_,hd,rfl⟩,sdiff_nonempty.mpr (hx D hd)⟩)
    have hl := hz'.trans (cut.mpr hD)
    exact ⟨Z,mem_union_right _ (mem_filter.mpr
      ⟨hz,(card_le_card hl).trans hk,F,hf,hl.trans hU⟩),
      (hl.trans hU).trans (hu.trans sdiff_subset)⟩
  · intro Z hz
    rcases mem_union.mp hz with hz | hz
    · exact ⟨(lives (mem_filter.mp hz).1).2,up _ (mem_filter.mp hz).1⟩
    · obtain ⟨hZ,_,F,hF,hs⟩ := mem_filter.mp hz
      obtain ⟨E,he,h⟩ := up F hF
      exact ⟨(lives hZ).2,_,he,hs.trans h⟩

theorem hazard (ha : A ⊆ H) (hf : F ∈ live A X) : ¬ Legal H (X ∪ F) := by
  obtain ⟨E,he,rfl⟩ := (lives hf).1
  exact fun hl => hl E (ha he) (cut.mp Subset.rfl)

theorem active_size (hr : ranked A W k) (hf : F ∈ live A X) :
    F ⊆ W ∧ F.card ≤ k := by
  obtain ⟨E,he,rfl⟩ := (lives hf).1
  exact ⟨sdiff_subset.trans (hr E he).2.1,(card_le_card sdiff_subset).trans (hr E he).2.2⟩

def blocked (H : Graph V) (W Y : Finset V) := W.filter fun v => ¬Legal H (insert v Y)

theorem falls (hu : X ⊆ Y) : blocked H W X ⊆ blocked H W Y := by
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,fun h =>
    (mem_filter.mp hv).2 (h.mono (insert_subset_insert v hu))⟩

theorem obstructed (hv : v ∈ blocked H W Y) : found H (insert v Y) ∈ induced H (insert v Y) := by
  have hu := (mem_filter.mp hv).2
  unfold Legal at hu
  push Not at hu
  obtain ⟨E,he,hs⟩ := hu
  have h : (induced H (insert v Y)).Nonempty := ⟨E,mem_filter.mpr ⟨he,hs⟩⟩
  rw [found,dif_pos h]
  exact h.choose_spec

end
end Flagship.Containers.Routing

import CubeDistance

/-!
# The best correction after seeing the sample versus assignments made in advance
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def clean (H : Graph V) (X : Finset V) : ℕ :=
  sInf {n : ℕ | ∃ I : Finset V, Legal H I ∧ (X \ I).card = n}

def edits (H : Graph V) (X : Finset V) : ℝ := clean H X

theorem clean_exists (hb : Based H W) (X : Finset V) :
    ∃ I, Legal H I ∧ (X \ I).card = clean H X := by
  have hn : Legal H ∅ := fun E he hs =>
    (hb E he).1.ne_empty (subset_empty.mp hs)
  exact Nat.sInf_mem (s := {n : ℕ | ∃ I : Finset V, Legal H I ∧ (X \ I).card = n})
    ⟨_,∅, hn,rfl⟩

theorem clean_le (hl : Legal H I) (X : Finset V) :
    clean H X ≤ (X \ I).card :=
  Nat.sInf_le (s := {n : ℕ | ∃ I : Finset V, Legal H I ∧ (X \ I).card = n}) ⟨I,hl,rfl⟩

theorem clean_eq_zero (hl : Legal H X) : edits H X = 0 := by
  have h := clean_le hl X
  simp at h
  simp only [edits,h,Nat.cast_zero]

theorem clean_steps (hb : Based H W) : UnitSteps (edits H) := by
  intro X v
  obtain ⟨I,hi,hi'⟩ := clean_exists hb (insert v X)
  obtain ⟨U,hu,hu'⟩ := clean_exists hb X
  have hm := (clean_le hi X).trans (card_le_card
    (sdiff_subset_sdiff (subset_insert v X) Subset.rfl))
  rw [hi'] at hm
  have hs : insert v X \ U ⊆ insert v (X \ U) := by
    intro w hw
    obtain ⟨hw,h⟩ := mem_sdiff.mp hw
    exact mem_insert.mpr ((mem_insert.mp hw).imp_right fun e => mem_sdiff.mpr ⟨e,h⟩)
  have hd := (clean_le hu (insert v X)).trans
    ((card_le_card hs).trans (card_insert_le v _))
  rw [hu'] at hd
  unfold edits
  exact ⟨by exact_mod_cast hm,by exact_mod_cast hd⟩

theorem clean_loss (ha : 0 ≤ a) (hb : Based H W) :
    law W a (edits H) ≤ loss (odds (2*a)) H W :=
  distance_bound ha hb (clean_steps hb) (fun _ => clean_eq_zero)

theorem clean_seen {J : V → Graph V} (hj : Points W H J) (X : Finset V) :
    clean H X ≤ (seen W J X).card := by
  have hl : Legal H (X \ seen W J X) := by
    intro E he hs
    obtain ⟨v,hv,hm⟩ := hj.1 E he
    exact (mem_sdiff.mp (hs (hj.2 v hv E hm).1)).2 (mem_filter.mpr
      ⟨hv,fun h => h E hm (hs.trans sdiff_subset)⟩)
  have ht := clean_le hl X
  rw [sdiff_sdiff_self_left] at ht
  exact ht.trans (card_le_card inter_subset_right)

theorem lower_charge (ha : 0 ≤ a) {J : V → Graph V} (hj : Points W H J) :
    law W a (edits H) ≤ charge W a J :=
  law_mono ha (fun X _ => Nat.cast_le.mpr (clean_seen hj X))



end
end Flagship.Containers.Routing

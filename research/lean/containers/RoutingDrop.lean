import RoutingMass

/-!
# A cheap singleton decision whenever the section has a large probability loss
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


def induced (H : Graph V) (C : Finset V) : Graph V := H.filter fun E => E ⊆ C

def residual (H : Graph V) (S W : Finset V) : Graph V :=
  (induced H (S ∪ W)).image (fun E => E \ S)

theorem cut : E \ S ⊆ W ↔ E ⊆ S ∪ W := by
  constructor
  · intro h v hv
    by_cases hs : v ∈ S
    · exact mem_union_left _ hs
    · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hv,hs⟩))
  · intro h v hv
    exact (mem_union.mp (h (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2

theorem residual_legal (hY : Y ⊆ W) :
    Legal (residual H S W) Y ↔ Legal H (S ∪ Y) := by
  constructor
  · intro h E he hs
    have hE : E ∈ induced H (S ∪ W) :=
      mem_filter.mpr ⟨he,hs.trans (union_subset_union_right hY)⟩
    exact h _ (mem_image_of_mem _ hE) (cut.mpr hs)
  · intro h F hf hs
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    exact h E (mem_filter.mp he).1 (cut.mp hs)

theorem residual_mass (H : Graph V) (S W : Finset V) (t : ℝ) :
    downMass t (Legal (residual H S W)) W = sectionMass t H S W := by
  apply sum_congr rfl
  intro Y hY
  simp only [downWeight,residual_legal (mem_powerset.mp hY)]

theorem residual_ok (hS : Legal H S) (hr : ∀ E ∈ H, E.card ≤ r) :
    ∀ E ∈ residual H S W, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ r := by
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨hm,hu⟩ := mem_filter.mp he
  exact ⟨sdiff_nonempty.mpr (hS E hm),cut.mpr hu,(card_le_card sdiff_subset).trans (hr _ hm)⟩

theorem lift_cover (hg : Covers G (residual H S W)) : Covers G (induced H (S ∪ W)) := by
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := hg.1 _ (mem_image_of_mem _ he)
    exact ⟨F,hf,hs.trans sdiff_subset⟩
  · intro F hf
    obtain ⟨hne,E,he,hs⟩ := hg.2 F hf
    obtain ⟨D,hd,rfl⟩ := mem_image.mp he
    exact ⟨hne,D,hd,hs.trans sdiff_subset⟩

theorem drop (ht : 0 < t) (hb : β ≤ 1) (hs : Legal H S)
    (hl : β * Real.log (1+t) * W.card < loss t (residual H S W) W) :
    ∃ v ∈ W, sectionMass t H (insert v S) (W.erase v) ≤
      (1-β) * sectionMass t H S W := by
  unfold loss at hl
  rw [residual_mass] at hl
  let Z := sectionMass t H S W
  have hz : 0 < Z := zero_lt_one.trans_le (at_least_one ht.le hs W)
  let L := Real.log (1+t)
  have hL : 0 < L := Real.log_pos (by linarith)
  let c := (1+t)*L/t
  have hc : c*t = (1+t)*Real.log (1+t) := div_mul_cancel₀ _ ht.ne'
  have ent := downset_entropy ht.le hc (fun Y => Legal H (S ∪ Y))
    (fun Y X hy hx => hy.mono (union_subset_union_right hx)) W
  rw [←sum_yes,←mul_assoc,hc] at ent
  by_contra! h
  have hsum : W.card * ((1-β) * Z) ≤
      ∑ v ∈ W, sectionMass t H (insert v S) (W.erase v) := by
    simpa using sum_le_sum (s := W) (fun v hv => (h v hv).le)
  have hp : 0 ≤ (1-β)*Z := mul_nonneg (sub_nonneg.mpr hb) hz.le
  apply lt_irrefl (Z * Real.log Z)
  calc
    _ < Z * (L * W.card - β * L * W.card) := mul_lt_mul_of_pos_left (by
      unfold L Z
      linarith) hz
    _ = L * (W.card * ((1-β)*Z)) := by ring
    _ ≤ (1+t)*L * (∑ v ∈ W, sectionMass t H (insert v S) (W.erase v)) :=
      mul_le_mul (le_mul_of_one_le_left hL.le (by linarith)) hsum (by positivity)
        (by positivity)
    _ ≤ _ := ent

end
end Flagship.Containers.Routing

import LocalExchange

/-!
# A rejected element cannot extend the rank of a larger prefix
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

/-- The failure is witnessed strictly earlier in the order. -/
def struck (P : Finset V → Prop) (f : V → ℕ) (X : Finset V) (v : V) : Prop :=
  v ∈ X ∧ ∃ Y ⊆ X, P Y ∧ ¬P (insert v Y) ∧ ∀ w ∈ Y, f w < f v

def rejected (P : Finset V → Prop) (f : V → ℕ) (X : Finset V) :=
  X.filter (struck P f X)


theorem struck_mono (h : struck P f X v) (hs : X ⊆ Y) : struck P f Y v := by
  obtain ⟨hv,Z,hz,hl,hn,he⟩ := h
  exact ⟨hs hv,Z,hz.trans hs,hl,hn,he⟩

theorem edge_witness (h : ExchangeOn P C) (hf : Injective f) (hn : ¬ P X) :
    ∃ v, struck P f X v := by
  let T := X.powerset.filter fun I => ¬ P I
  have ht : T.Nonempty := ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hn⟩⟩
  obtain ⟨Z,hz,hmin⟩ := exists_min_image T Finset.card ht
  obtain ⟨hw,h₀⟩ := mem_filter.mp hz
  have hs := mem_powerset.mp hw
  have hZ : Z.Nonempty := nonempty_iff_ne_empty.mpr fun e => h₀ (e.symm ▸ h.empty)
  obtain ⟨v,hv,hmax⟩ := exists_max_image Z f hZ
  have he : P (Z.erase v) := by
    by_contra hu
    exact (card_erase_lt_of_mem hv).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v Z).trans hs),hu⟩))
  refine ⟨v,hs hv,Z.erase v,(erase_subset _ _).trans hs,he,by rwa [insert_erase hv],?_⟩
  intro w hw
  exact lt_of_le_of_ne (hmax _ (mem_erase.mp hw).2) fun heq => (mem_erase.mp hw).1 (hf heq)

theorem replace_last (h : ExchangeOn P C) (hx : X ⊆ C) (hy : Y ⊆ X)
    (hp : P Y) (hn : ¬P (insert v Y)) (hi : I ⊆ X) (hl : P I) :
    ∃ Z ⊆ X.erase v, P Z ∧ I.card ≤ Z.card := by
  let T := X.powerset.filter fun U => Y ⊆ U ∧ P U
  have ht : T.Nonempty := ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr hy,Subset.rfl,hp⟩⟩
  obtain ⟨Z,hz,hmax⟩ := exists_max_image T Finset.card ht
  obtain ⟨hw,hY,hZ⟩ := mem_filter.mp hz
  have hs := mem_powerset.mp hw
  have hv : v ∉ Z := fun hz => hn (h.down (insert_subset hz hY) (hs.trans hx) hZ)
  refine ⟨Z,subset_erase.mpr ⟨hs,hv⟩,hZ,le_of_not_gt fun hgt => ?_⟩
  obtain ⟨w,hw,hnw,hu⟩ := h.grow (hs.trans hx) (hi.trans hx) hZ hl hgt
  have hh : insert w Z ∈ T :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (hi hw) hs),
      hY.trans (subset_insert w Z),hu⟩
  have he := hmax _ hh
  rw [card_insert_of_notMem hnw] at he
  omega



end
end Flagship.Containers.Routing

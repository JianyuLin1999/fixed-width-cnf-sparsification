import ShallowPrice
import DegreeSections

/-!
# The same trace bounds hold after forcing and taking minimal edges
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


theorem Growth.pull (hg : Growth H D) (U : Finset V)
    (ha : ∀ E ∈ A, ∃ F ∈ H, F \ U = E) : Growth A D := by
  intro E he C hs k
  obtain ⟨F,hf,rfl⟩ := ha _ he
  have hi : layer A C (k+1) ⊆ layer H C (k+1) := by
    intro T ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    obtain ⟨hn,G,hm,rfl⟩ := mem_view.mp h
    obtain ⟨J,hj,rfl⟩ := ha _ hm
    refine mem_filter.mpr ⟨mem_view.mpr ⟨hn,J,hj,?_⟩,h'⟩
    ext v
    simp only [mem_inter,mem_sdiff]
    have hx (hv : v ∈ C) := (mem_sdiff.mp (hs hv)).2
    tauto
  exact (Nat.cast_le.mpr (card_le_card hi)).trans (hg F hf C (hs.trans sdiff_subset) k)

theorem Growth.sub (hg : Growth H D) (ha : A ⊆ H) : Growth A D :=
  hg.pull ∅ (fun E he => ⟨E,ha he,sdiff_empty⟩)

theorem project (he : E ∈ trim (residual H S W)) :
    ∃ F ∈ trim H, F \ S = E := by
  obtain ⟨F,hf,rfl⟩ := mem_image.mp (trim_subset _ he)
  obtain ⟨hF,hh⟩ := mem_filter.mp hf
  obtain ⟨G,hg,hGF⟩ := trim_cover H F hF
  have hm : G \ S ∈ residual H S W :=
    mem_image_of_mem (fun J => J \ S) (show G ∈ induced H (S ∪ W) from
      mem_filter.mpr ⟨trim_subset H hg,hGF.trans hh⟩)
  exact ⟨G,hg,(mem_filter.mp he).2 _ hm (sdiff_subset_sdiff hGF Subset.rfl)⟩

theorem carry (hg : Growth (trim H) D) (S W : Finset V) :
    Growth (trim (residual H S W)) D :=
  hg.pull S (fun _ he => project he)

theorem on_minimum (hb : Based H W) (hg : Growth (trim H) D) (hd : 0 < D)
    (hq : 0 < q) (ht : 12*D*q ≤ t) (ht' : t ≤ 1) :
    Pays H W q t (t/(4*q)) :=
  Degree.extend hb (le_trans (by positivity) ht) (trim_subset _) (trim_cover _)
    (quarter (fun E he => hb E (trim_subset _ he)) hg hd hq ht ht')

end
end Flagship.Containers.Routing.Traces

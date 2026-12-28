import TraceBiclique

/-!
# Weight of three cyclic directed differences
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

/-- The vertices missed by the first cover and bought by the second. -/
def stepSet (D : Finset V) (f : I → Finset V) (i j : I) :=
  (D \ f i) ∩ f j

theorem stepSet_disjoint (D : Finset V) (f : I → Finset V) (i j k : I) :
    Disjoint (stepSet D f i j) (stepSet D f j k) :=
  disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_inter.mp hx).2

theorem trace_circuit (hw : ∀ v, 0 < w v) (ht : R₀.card = 3)
    (hd : ∀ i ∈ R₀, ∀ j ∈ R₀, i ≠ j → t ≤ mass w (stepSet D f i j)) :
    3*t ≤ mass w D := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp ht
  have hs (i j) : stepSet D f i j ⊆ D := inter_subset_left.trans sdiff_subset
  have hm := vol_mono hw (union_subset (union_subset (hs i j) (hs j k)) (hs k i))
  unfold vol at hm
  rw [sum_union (disjoint_union_left.mpr ⟨(stepSet_disjoint D f k i j).symm,
    stepSet_disjoint D f j k i⟩),sum_union (stepSet_disjoint D f i j k)] at hm
  have h₁ := hd i (by simp) j (by simp) hij
  have h₂ := hd j (by simp) k (by simp) hjk
  have h₃ := hd k (by simp) i (by simp) hik.symm
  unfold mass at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,hm]

def traceFront (H : Graph V) (L A : Finset V) := A.biUnion (adj H L)

theorem trace_step (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (ha : A ⊆ living W f J) (hi : i ∈ J)
    (hn : ¬ A \ f j ⊆ A \ f i) :
    1 ≤ mass w (stepSet (traceFront H (living W f J) A) f i j) := by
  obtain ⟨x,hx,hn⟩ := not_subset.mp hn
  obtain ⟨hx,hj⟩ := mem_sdiff.mp hx
  have hf : x ∈ f i := by_contra fun h => hn (mem_sdiff.mpr ⟨hx,h⟩)
  refine (omitted_neighbors_unit hw hr hc ho (ha hx) hi hf).trans (vol_mono hw ?_)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,hy'⟩,?_⟩
  obtain ⟨v,hv,hv'⟩ := touches.mp (ho j).2.2 _ (adj_mem.mp hy).2
  rcases mem_insert.mp hv with rfl|hv
  · exact False.elim (hj hv')
  exact (mem_singleton.mp hv) ▸ hv'

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

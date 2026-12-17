import BarrierSection

/-!
# Legal sets and product optimizers
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

def Stored (H : Graph V) (W : Finset V) := ∀ E ∈ H, E ⊆ W

theorem drop_right (hd : Disjoint W D) (hh : Stored H W)
    (hy : Y ⊆ D) (hl : Legal H X) : Legal H (X ∪ Y) := by
  intro E he hx
  exact hl _ he (fun _ hv => (mem_union.mp (hx hv)).resolve_right
    (disjoint_left.mp (hd.mono_right hy) (hh _ he hv)))

theorem on_union (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D)
    (hx : X ⊆ W) (hy : Y ⊆ D) : Legal (H ∪ G) (X ∪ Y) ↔ Legal H X ∧ Legal G Y := by
  constructor
  · intro hl
    exact ⟨fun F hf h => hl F (mem_union_left _ hf) (h.trans subset_union_left),
      fun F hf h => hl F (mem_union_right _ hf) (h.trans subset_union_right)⟩
  · rintro ⟨ha,hb⟩ E he
    rcases mem_union.mp he with he|he
    · exact drop_right hd hh hy ha _ he
    · rw [union_comm]
      exact drop_right hd.symm hg hx hb _ he

theorem factor_Z (hd : Disjoint W D) (hh : Stored H W) (hg : Stored G D) (t : ℝ) :
    Sprinkle.Z (H ∪ G) (W ∪ D) t ∅ =
      Sprinkle.Z H W t ∅ * Sprinkle.Z G D t ∅ := by
  rw [start,start,start]
  refine independent hd t ?_
  intro X hx Y hy
  simp only [okay,on_union hd hh hg hx hy]
  split_ifs <;> simp_all

theorem choose_stored (H : Graph V) (W X : Finset V) (t u : ℝ) :
    ∃ A, Stored A W ∧ Allows H W X A ∧ ratio A W t u = value H W t u X :=
  ⟨_,fun _ h => mem_powerset.mp
    (mem_powerset.mp (mem_filter.mp (achieve H W X t u).choose_spec.1).1 h),
    (mem_filter.mp (achieve H W X t u).choose_spec.1).2,rfl⟩

theorem applied (ha : Allows H W X A) (hs : Stored H W) (hy : Legal A Y) :
    Legal H (X ∪ Y) := by
  have h := ha (Y ∩ W) inter_subset_right (hy.mono inter_subset_left)
  intro E he he'
  exact h E he (fun _ hv => mem_union.mpr ((mem_union.mp (he' hv)).imp_right
    (fun h => mem_inter.mpr ⟨h,hs _ he hv⟩)))

end
end Flagship.Containers.Routing.RatioBound.Barrier

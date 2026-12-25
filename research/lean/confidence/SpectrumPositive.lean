import SpectrumDistance

/-!
# Deleting zero-weight entries without losing a column
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def support (W : Finset V) (w : V → ℝ) := W.filter fun v => 0 < w v

def pad (w : V → ℝ) (v : V) := if 0 < w v then w v else 1

omit [DecidableEq V] in
theorem pad_pos (w : V → ℝ) (v : V) : 0 < pad w v := by unfold pad; split <;> linarith

theorem remove_zero (hw : ∀ v, 0 ≤ w v) (hb : Based H W)
    (hc : Costly H w T) : Costly (induced H (support W w)) (pad w) T := by
  let Z := W \ support W w
  have hz : Fragments.price w (singles Z) = 0 := by
    rw [sites_price]
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hv
    exact le_antisymm (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ha,h⟩))) (hw v)
  intro G hg
  have hh : Hits (G ∪ singles Z) H := by
    constructor
    · intro E he
      by_cases hs : E ⊆ support W w
      · obtain ⟨F,hf,hf'⟩ := hg.1 _ (mem_filter.mpr ⟨he,hs⟩)
        exact ⟨F,mem_union_left _ hf,hf'⟩
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hs
      have hm : v ∈ Z := mem_sdiff.mpr ⟨(hb E he).2 hv,hv'⟩
      exact ⟨{v},mem_union_right _ (mem_image_of_mem _ hm),singleton_subset_iff.mpr hv⟩
    intro F hf
    rcases mem_union.mp hf with h|h
    · exact hg.2 _ h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact singleton_nonempty v
  have hl : Fragments.price w (G ∪ singles Z) + Fragments.price w (G ∩ singles Z) =
      Fragments.price w G + Fragments.price w (singles Z) :=
    by unfold Fragments.price; exact sum_union_inter
  have hn : 0 ≤ Fragments.price w (G ∩ singles Z) :=
    sum_nonneg fun _ _ => prod_nonneg fun v _ => hw v
  have hu : Fragments.price w G ≤ Fragments.price (pad w) G := by
    refine sum_le_sum fun F _ => prod_le_prod (fun v _ => hw v) (fun v _ => ?_)
    unfold pad; split <;> linarith
  linarith [hc _ hh]

theorem support_mass (hw : ∀ v, 0 ≤ w v) (h : S ⊆ W) :
    (∑ v ∈ S ∩ support W w, pad w v) = ∑ v ∈ S, w v := by
  refine Eq.trans ?_ (sum_subset (show S ∩ support W w ⊆ S from inter_subset_left) (f:=w) ?_)
  · exact sum_congr rfl fun v hv => if_pos (mem_filter.mp (mem_inter.mp hv).2).2
  intro v hv hn
  exact le_antisymm (le_of_not_gt fun hp => hn
    (mem_inter.mpr ⟨hv,mem_filter.mpr ⟨h hv,hp⟩⟩)) (hw v)

theorem trim (hw : ∀ v, 0 ≤ w v) (hb : Pure H W w T B) :
    Pure (induced H (support W w)) (support W w) (pad w) T (B ∩ support W w) := by
  refine ⟨inter_subset_right,(support_mass hw hb.1).trans hb.2.1,touches.mpr ?_⟩
  intro E he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  obtain ⟨v,hv,hv'⟩ := touches.mp hb.2.2 _ h
  exact ⟨v,hv,mem_inter.mpr ⟨hv',h' hv⟩⟩

end
end Flagship.Containers.Routing.Precision.Spectrum

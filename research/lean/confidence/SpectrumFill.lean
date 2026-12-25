import SpectrumMenu
import SpectrumRestore

/-!
# Restoring a common price while keeping all directed distances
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

variable {f : Fin (n+1) → Finset V}

theorem exact_price (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (ha : ∀ i, Hits (singles (f i)) H) :
    Costly (model r (n+1)) (table f w) T := by
  intro J hj
  choose L hL hkey hget using lifted hw (active f) (pattern f)
  have hk : Hits (J.biUnion L) H := by
    constructor
    · intro E he
      have hz (i) : ¬ Disjoint E (f i) := not_disjoint_iff.mpr (touches.mp (ha i) E he)
      obtain ⟨D,hD,hs⟩ := hj.1 _ (pattern_edge f (hr E he).2.2 hz)
      obtain ⟨R',hR,hr'⟩ := hget D _ inter_subset_right hs
      exact ⟨R',mem_biUnion.mpr ⟨D,hD,hR⟩,hr'.trans inter_subset_left⟩
    intro D hd
    obtain ⟨B,hb,hb'⟩ := mem_biUnion.mp hd
    exact image_nonempty.mp ((hkey B D hb').symm ▸ hj.2 _ hb)
  exact (hc _ hk).trans ((union_cost hw J L).trans (sum_le_sum (fun D _ => hL D)))

theorem fill_panel (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hr' : 1 ≤ r)
    (hc : Costly H w (T-R)) (ha : ∀ i, Hits (singles (f i)) H)
    (hs : ∀ i j, i ≠ j → 1/4 ≤ mass w (f i \ f j))
    (hu : ∀ i, mass w (f i) ≤ T+δ)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hd : 0 ≤ δ) (hl : R+δ ≤ 1) :
    Panel r T (n+1) (addCommon (table f w) R) := by
  have hn (D) : 0 ≤ table f w D := sum_nonneg fun v _ => (hw v).le
  refine ⟨?_,?_,?_⟩
  · intro D
    refine ⟨(hn D).trans (common_le hR D),?_⟩
    have he : table f w D ≤ T+δ := by
      by_cases h : D.Nonempty
      · obtain ⟨i,hi⟩ := h
        have h₁ := single_le_sum (f:=table f w) (fun D _ => hn D)
          (show D ∈ column i by simpa [column] using hi)
        rw [column_sum] at h₁
        exact h₁.trans (hu i)
      have he : (active f).filter (fun v => pattern f v = D) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        obtain ⟨hb,he⟩ := mem_filter.mp hv
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
        exact h ⟨i,he ▸ (show i ∈ pattern f v by simpa [pattern] using hi)⟩
      rw [table,masses,he,sum_empty]
      positivity
    unfold addCommon
    split <;> linarith
  · intro i j hij
    rw [common_gap,gap_sum]
    exact hs i j hij
  have h₁ := common_cost hr' hn hR (exact_price hw hr hc ha)
  rwa [sub_add_cancel] at h₁

end
end Flagship.Containers.Routing.Precision.Spectrum

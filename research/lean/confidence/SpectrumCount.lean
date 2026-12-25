import SpectrumRealize
import SpectrumLimit

/-!
# The limit is the maximum number of minimum pure covers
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

def optimizers (H : Graph V) (W : Finset V) (w : V → ℝ) (T : ℝ) :=
  W.powerset.filter (Pure H W w T)

theorem count_le (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T) :
    (optimizers H W w T).card ≤ index r T := by
  let e := (optimizers H W w T).equivFin.symm
  exact contains hw hr hc (Subtype.val_injective.comp e.injective)
    (fun i => (mem_filter.mp (e i).property).2)

theorem attained (hr : 1 ≤ r) (hT : 0 ≤ T) :
    ∃ (W : Finset (Row (index r T))) (H : Graph (Row (index r T)))
      (w : Row (index r T) → ℝ), (∀ v, 0 < w v) ∧ ranked H W r ∧ Costly H w T ∧
      (optimizers H W w T).card = index r T := by
  obtain ⟨W,H,w,f,hw,ha,hc,hi,hp⟩ := one_system (realize hr hT)
  refine ⟨W,H,w,hw,ha,hc,le_antisymm (count_le hw ha hc) ?_⟩
  have hs : univ.image f ⊆ optimizers H W w T := by
    intro D hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_powerset.mpr (hp i).1,hp i⟩
  simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
    using card_le_card hs

theorem below_one (hr : 1 ≤ r) (hT : 0 ≤ T) (ht : T < 1) : index r T = 1 := by
  refine le_antisymm (le_of_not_gt ?_) (index_pos hr hT)
  intro hn
  obtain ⟨W,H,w,f,hw,_,hc,hi,hp⟩ := one_system (truncate (realize hr hT) (show 1+1 ≤ _ from hn))
  have h := (hp 0).distance (hp 1) hc hw (hi.ne (by decide))
  have h₁ := h.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun v _ _ => (hw v).le))
  exact ht.not_ge (h₁.trans (hp 0).2.1.le)

end
end Flagship.Containers.Routing.Precision.Spectrum

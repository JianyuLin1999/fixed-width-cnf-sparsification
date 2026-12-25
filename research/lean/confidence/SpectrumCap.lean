import SpectrumCommon
import SpectrumCompact

/-!
# A single bound on separated near covers throughout a bounded interval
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

variable {u : Row n → ℝ}

theorem raise_relaxed (hr : 1 ≤ r) (hM : T ≤ M) (hu : Relaxed r T δ n u) :
    Relaxed r M δ n (addCommon u (M-T)) := by
  have ha := sub_nonneg.mpr hM
  refine ⟨?_,?_,?_,?_⟩
  · intro D
    refine ⟨(hu.1 D).1.trans (common_le ha D),?_⟩
    unfold addCommon
    split <;> linarith [(hu.1 D).2]
  · intro i
    rw [common_column]
    constructor <;> linarith [(hu.2.1 i).1,(hu.2.1 i).2]
  · intro i j hij
    rw [common_gap]
    exact hu.2.2.1 i j hij
  have ht := common_cost hr (fun D => (hu.1 D).1) ha hu.2.2.2
  rwa [show T - (n:ℝ)*(2*δ) + (M-T) = M - n*(2*δ) by ring] at ht

theorem cap (hr : 1 ≤ r) (hM : 0 ≤ M) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1/8 ∧ ∀ T, 0 ≤ T → T ≤ M →
      ∀ u, ¬ Relaxed r T x (index r M+1) u := by
  obtain ⟨x,hx,hx',hx''⟩ := gap r _ M (maximal r hM)
  exact ⟨x,hx,hx',fun _ _ hu _ hv => hx'' _ (raise_relaxed hr hu hv)⟩

theorem shrink_pack (h : Pack H W w T δ n) (hd : δ ≤ x) : Pack H W w T x n := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨f,fun i => ?_,hs⟩
  obtain ⟨hb,hl,hu,G,hg,hc⟩ := hf i
  exact ⟨hb,by linarith,by linarith,G,hg,by linarith⟩

end
end Flagship.Containers.Routing.Precision.Spectrum

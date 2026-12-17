import RetentionWindow

/-!
# Uniform literal stability for direct and existential decompositions
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}

open Robust.Cube

open Flagship.Projected Typical Filter
variable {Y A : Type} {β δ ε : ℝ} {t m : ℕ}


theorem stable (hk : 2 ≤ k) (ht : 1 ≤ t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : heightBound k ≤ ε*w)
    (J : Finset Y) (F : Y → CNF (Board k t w)) (hf : ∀ i ∈ J, Width (F i) k)
    (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hm : (J.card:ℝ) ≤ (1-δ)*Real.exp (slope k*ε*t*w))
    (hh : (distance (J.biUnion fun i => models (F i)) (models (original k t w)):ℝ) ≤
      δ*(models (original k t w)).card) :
    ∃ i ∈ J, (1-ε)*(original k t w).card <
      ((intersection (F i) (original k t w)).card:ℝ) := by
  obtain ⟨hw,ha,he,h⟩ := regular_params hk ht hε hε' hs hδ' hm
  simpa only [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] using retention hk hw
    (by positivity) (by linarith) ha he J F hf hδ h hh

theorem stable_projected (hk : 2 ≤ k) (ht : 1 ≤ t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : heightBound k ≤ ε*w)
    {B : Y → Type} [∀ i, Fintype (B i)] (J : Finset Y) (F : (i : Y) → CNF (Board k t w ⊕ B i))
    (hf : ∀ i ∈ J, Width (F i) k)
    (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hm : (witnesses J B:ℝ) ≤ (1-δ)*Real.exp (slope k*ε*t*w))
    (hh : (distance (J.biUnion fun i => project (F i)) (models (original k t w)):ℝ) ≤
      δ*(models (original k t w)).card) :
    ∃ i ∈ J, (1-ε)*(original k t w).card <
      ((intersection (F i) (replica k (board k t w) Sum.inl)).card:ℝ) := by
  obtain ⟨hw,ha,he,h⟩ := regular_params hk ht hε hε' hs hδ' hm
  simpa only [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] using projected_retention hk hw
    (by positivity) (by linarith) ha he J F hf hδ h hh

theorem stable_or_long (hk : 2 ≤ k) (ht : 1 ≤ t) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hs : heightBound k ≤ ε*w)
    {B : Y → Type} [∀ i, Fintype (B i)] (J : Finset Y) (F : (i : Y) → CNF (Board k t w ⊕ B i))
    (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hm : (witnesses J B:ℝ) ≤ (1-δ)*Real.exp (slope k*ε*t*w))
    (hh : (distance (J.biUnion fun i => project (F i)) (models (original k t w)):ℝ) ≤
      δ*(models (original k t w)).card) :
    ∃ i ∈ J, (1-ε)*(original k t w).card <
      ((alternatives k (board k t w) Sum.inl (F i)).card:ℝ) := by
  obtain ⟨hw,ha,he,h⟩ := regular_params hk ht hε hε' hs hδ' hm
  rw [original_models hk] at hh
  simp only [original_size]
  simpa only [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] using projected_copies hk hw
    (by positivity) (by linarith) ha he J F hδ h hh

end
end Robust.Explicit

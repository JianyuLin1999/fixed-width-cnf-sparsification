import ExplicitSharp

/-!
# Near-unit incompressibility for overlaps, errors and existential witnesses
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


open Flagship.Projected Typical
variable {β δ : ℝ} {t m : ℕ}

def ready (k t w : ℕ) (β : ℝ) (m : ℕ) (δ : ℝ) :=
  4*m < (1-δ)*Real.exp (constant k*β*t*w)

theorem ready.paid (h : ready k t w β m δ) (hk : 2 ≤ k) (hw : 5 ≤ w)
    (hb : 0 ≤ β) (hd : 0 ≤ δ) :
    2*m*recallFee k t w β < 1-δ ∧ 2*m*precisionFee k t w β ≤ 1 := by
  have hh : 2*m*recallFee k t w β < 1-δ := by
    rw [recallFee,Real.exp_neg]
    rw [ready,← div_lt_iff₀ (Real.exp_pos _),div_eq_mul_inv] at h
    linarith only [h]
  exact ⟨hh,(mul_le_mul_of_nonneg_left (compare_errors (by omega) (by omega) hb)
    (by positivity)).trans (by linarith)⟩

/-- No bound on either width or the number of clauses sharing one positive support. -/
theorem resistance (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    {Y : Type} (J : Finset Y) (F : Y → CNF (Board k t w))
    (hδ : 0 ≤ δ) (h : ready k t w β J.card δ)
    (hh : (distance (J.biUnion fun i => models (F i)) (board k t w):ℝ) ≤ δ*(board k t w).card) :
    ∃ i ∈ J, (1-2*β)*cost k t w < ((supports (F i)).card:ℝ) := by
  obtain ⟨h₁,h₂⟩ := h.paid hk hw hb hδ
  refine signed_cost (V:=Board k t w) (Y:=Y) (δ:=δ) (p:=(1-2*β)*cost k t w) (S:=board k t w)
    (recall_positive k t w β).le (precision_positive k t w β).le
    (board_nonempty (w:=w) (t:=t) hk) ?_ J F h₁ h₂ ?_
  · intro W hW
    exact relative_cost (W:=W) hk hw hb hb' hgap he hW
  exact hh

theorem projected_resistance (hk : 2 ≤ k) (hw : 5 ≤ w) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hgap : 512*((k:ℝ)+1) ≤ β*w) (he : (overhead k:ℝ) ≤ β*fieldSize (dim k w))
    {Y : Type} {A : Y → Type} [∀ i, Fintype (A i)] (J : Finset Y)
    (F : (i : Y) → CNF (Board k t w ⊕ A i))
    (hδ : 0 ≤ δ) (h : ready k t w β (witnesses J A) δ)
    (hh : (distance (J.biUnion fun i => project (F i)) (board k t w):ℝ) ≤ δ*(board k t w).card) :
    ∃ i ∈ J, (1-2*β)*cost k t w < ((exposed (F i)).card:ℝ) := by
  obtain ⟨h₁,h₂⟩ := h.paid hk hw hb hδ
  refine projected_cost (V:=Board k t w) (Y:=Y) (δ:=δ) (p:=(1-2*β)*cost k t w) (S:=board k t w) (A:=A)
    (recall_positive k t w β).le (precision_positive k t w β).le
    (board_nonempty (w:=w) (t:=t) hk) ?_ J F h₁ h₂ ?_
  · intro W hW
    exact relative_cost (W:=W) hk hw hb hb' hgap he hW
  exact hh

end
end Robust.Explicit

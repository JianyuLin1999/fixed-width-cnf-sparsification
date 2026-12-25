import SpectrumLift

/-!
# A finite system of polynomial inequalities for each number of covers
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

def Fits (r : ℕ) (T : ℝ) (n : ℕ) (u : Row n → ℝ) : Prop :=
  (∀ D, 0 ≤ u D) ∧
    (∀ i, (∑ D ∈ column i, u D) = T) ∧
    (∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ D ∈ column i \ column j, u D) ∧
    Costly (model r n) u T

def Feasible (r : ℕ) (T : ℝ) (n : ℕ) : Prop :=
  ∃ u, Fits r T n u

def Relaxed (r : ℕ) (T δ : ℝ) (n : ℕ) (u : Row n → ℝ) : Prop :=
  (∀ D, 0 ≤ u D ∧ u D ≤ T+1) ∧
    (∀ i, T-δ ≤ (∑ D ∈ column i, u D) ∧ (∑ D ∈ column i, u D) ≤ T+δ) ∧
    (∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ D ∈ column i \ column j, u D) ∧
    Costly (model r n) u (T - n * (2 * δ))

theorem relaxed_table (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hT : 0 ≤ T) (hd : δ ≤ 1)
    {f : Fin (n+1) → Finset V} (hf : ∀ i, Near H W w T δ (f i))
    (hs : ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ v ∈ f i \ f j, w v) :
    Relaxed r T δ (n+1) (table f w) := by
  have hn (D) : 0 ≤ table f w D := sum_nonneg fun v _ => (hw v).le
  refine ⟨?_,?_,?_,transfer_price hw hr hc hf⟩
  · intro D
    refine ⟨hn D,?_⟩
    by_cases h : D.Nonempty
    · obtain ⟨i,hi⟩ := h
      have hu := single_le_sum (f:=table f w) (fun D _ => hn D)
        (show D ∈ column i by simpa [column] using hi)
      rw [column_sum] at hu
      linarith [(hf i).2.2.1]
    have he : (active f).filter (fun v => pattern f v = D) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      obtain ⟨ha,hd⟩ := mem_filter.mp hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact h ⟨i,hd ▸ (show i ∈ pattern f v by simpa [pattern] using hi)⟩
    rw [table,masses,he,sum_empty]
    positivity
  · intro i
    rw [column_sum]
    exact ⟨(hf i).2.1,(hf i).2.2.1⟩
  intro i j hij
  rw [gap_sum]
  exact hs i j hij

theorem approximate (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hT : 0 ≤ T) (hd : δ ≤ 1)
    (hp : Pack H W w T δ (n+1)) :
    ∃ u, Relaxed r T δ (n+1) u := by
  obtain ⟨f,hf,hs⟩ := hp
  exact ⟨table f w,relaxed_table hw hr hc hT hd hf hs⟩

end
end Flagship.Containers.Routing.Precision.Spectrum

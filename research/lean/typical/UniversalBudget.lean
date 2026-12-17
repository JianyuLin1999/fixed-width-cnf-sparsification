import AdaptiveLaw

/-!
# An unconditional theorem for the entire dense exponential envelope

One random host works against all choices of piece counts, tolerances
and per-piece witness alphabets in the ranges below.
-/
namespace Typical.Budget
open Filter Finset Signal Induced Flagship.Projected Flagship.Grouping ProjectedDictionary
open scoped Classical Topology
noncomputable section
variable {n k M M' : ℕ} {e e' α δ c : ℝ} {H : Graph n k}

theorem Expensive.mono (h : Expensive H M e c) (hm : M' ≤ M) (he : e' ≤ e) :
    Expensive H M' e' c := by
  intro I aux J F hM hf herr
  exact h J F (hM.trans hm) hf (herr.trans (mul_le_mul_of_nonneg_right he (by positivity)))

theorem simultaneous (hk : 2 ≤ k) (hα : 0 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      WHP k (fun n H => ∀ M : ℕ, (M:ℝ) ≤ Real.exp (α*scale k n) →
        ∀ e : ℝ, e ≤ δ → Expensive H M e c) := by
  have hd : Real.exp (-(k:ℝ)*α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) hα)
  obtain ⟨c,hc,h⟩ := joint_order hk (Real.exp_pos _) hd
  refine ⟨c,hc,?_⟩
  intro δ hδ hδ'
  have hl : Profile.Lower k (envelope k α) (fun _ => δ) (Real.exp (-(k:ℝ)*α)) :=
    fun _ he D => lower_variable hk hα hδ hδ' he (envelope_limit hk hα) D _
      (Eventually.of_forall fun _ => le_rfl)
  apply (h _ _ hl).mono
  exact Eventually.of_forall fun _ _ h₁ _ hm _ he =>
    h₁.mono (Nat.cast_le.mp (hm.trans (Nat.le_ceil _))) he

theorem universal (hk : 2 ≤ k) (hα : 0 ≤ α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
        WHP k (fun n H => ∀ M : ℕ, (M:ℝ) ≤ Real.exp (α*scale k n) →
          ∀ e : ℝ, e ≤ δ → Expensive H M e c)) ∧
      (∀ n : ℕ, 0 < n → ∀ F : CNF (Fin n), Width F k → ∀ a,
        ∃ p, Realizes F k a p ∧ (p:ℝ)*(1+extra n k a) ≤ C*(n:ℝ)^k) := by
  obtain ⟨c,hc,h⟩ := simultaneous hk hα
  refine ⟨c,denseConstant k,hc,by unfold denseConstant constant alphabet overhead; positivity,h,?_⟩
  intro n hn F hw a
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa only [Fintype.card_fin] using dense hw hk a

end
end Typical.Budget

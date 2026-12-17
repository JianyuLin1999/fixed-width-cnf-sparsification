import HeredityOverlap

/-!
# Link recursion for suppressed events without a local size assumption
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a s δ b u c z M R : ℝ} {m k n r i h j d : ℕ}


/-- Every proper subset still allows the event, with bounded cost.
Completing the set reduces its probability by at least a factor eight. -/
def Controlled (H A : Graph V) (W X : Finset V) (t M : ℝ) (k : ℕ) : Prop :=
  ∀ E ∈ A, E ⊆ W ∧ E.card = k ∧ ∀ U ⊂ E, Legal H (X ∪ U) ∧ D H W t (X ∪ U) ≤ M ∧
    Z H W t (X ∪ E) ≤ 1/8 * Z H W t (X ∪ U)

theorem Controlled.link (hc : Controlled H A W X t M k) (S : Finset V) :
    Controlled H (sectionAt A S) W (X ∪ S) t M (k-S.card) := by
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  obtain ⟨hE,hSE⟩ := mem_filter.mp he
  obtain ⟨hw,hk,hu⟩ := hc E hE
  refine ⟨sdiff_subset.trans hw,by rw [card_sdiff_of_subset hSE,hk],fun U hU => ?_⟩
  have hs : S ∪ U ⊂ E := by
    refine ⟨union_subset hSE (hU.1.trans sdiff_subset),fun h => ?_⟩
    exact hU.2 (cut.mpr h)
  rw [union_assoc X S U,union_assoc X S (E \ S),union_sdiff_of_subset hSE]
  exact hu _ hs

theorem Controlled.packing (ht : 0 ≤ t) (hM : 1 ≤ M) (hR : 32*k*M ≤ R)
    (hc : Controlled H A W X t M k) :
    A.card * chance t^k ≤ R^k := by
  induction k using Nat.strong_induction_on generalizing X A with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with h₀|hk
    · subst k
      have h₁ : A ⊆ {∅} := fun E he => mem_singleton.mpr (card_eq_zero.mp (hc E he).2.1)
      have h₂ : A.card ≤ 1 := (card_le_card h₁).trans (by simp)
      simpa using (show (A.card:ℝ) ≤ 1 by exact_mod_cast h₂)
    obtain ⟨hw,hu⟩ := damped_sum hk hM hR
    have hn : 0 < M := by linarith
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hr : 0 < R := by nlinarith
    rcases A.eq_empty_or_nonempty with he|⟨E,hE⟩
    · subst A
      rw [card_empty,Nat.cast_zero,zero_mul]
      positivity
    have he (F) (hf : F ∈ A) := by
      have hs : ∅ ⊂ F := empty_ssubset.mpr (card_pos.mp ((hc F hf).2.1.symm ▸ hk))
      have h₀ := (hc F hf).2.2 _ hs
      rw [union_empty] at h₀
      exact h₀
    have hl := he E hE
    refine (Reach.packing ht hl.1 hw (fun F hf => ⟨(hc F hf).1,(hc F hf).2.1⟩)
      (fun F hf => (he F hf).2.2) ?_).trans ?_
    swap
    · refine (mul_le_mul_of_nonneg_left hl.2.1 (by positivity)).trans_eq ?_
      field_simp
    intro F hf B hb
    refine le_trans (overlap (R:=R) (chance_nn ht)
      (fun E hh => (hc E hh).2.1.trans (hc F hf).2.1.symm) ?_ hb) ?_
    swap
    · rwa [(hc F hf).2.1]
    intro S hs
    have hs' := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
    rw [(hc F hf).2.1]
    exact ih _ (by omega) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le k S.card)) (by norm_num)) hn.le).trans hR)
      (hc.link S)

end
end Flagship.Containers.Routing.Sprinkle.Heredity

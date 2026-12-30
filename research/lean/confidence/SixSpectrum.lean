import SixExclusion
import SplitFour

/-!
# Thirty-three optimal graph covers cost at least six
-/

namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I}

namespace Split

/-- The bound holds after subtracting the weight of the common intersection. -/
theorem residual_six (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 32 < J.card) : 6 ≤ left W w f T J := by
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (show 33 ≤ J.card from hn)
  have h : left W w f T S ≤ left W w f T J :=
    sub_le_sub_left ((of_optima hw hr hc hi ho).mono (core_anti hs)) _
  by_contra! ht
  have a : Six V I := ⟨H,W,w,T,f,S,hw,hr,hc,ho,he,h.trans_lt ht,
    focus_thirty_three hw hr hc hi ho he (h.trans_lt ht)⟩
  exact a.impossible

end Split

theorem pure_below_six (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (ht : T < 6) (J : Finset I) : J.card ≤ 32 := by
  by_contra! hn
  have he : Split.left W w f T J ≤ T := sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  exact ht.not_ge ((Split.residual_six hw hr hc hi ho hn).trans he)

theorem six_required (h : Feasible 2 T 33) : 6 ≤ T := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system h
  by_contra! ht
  have hh := pure_below_six hw hr hc hi ho ht univ
  simp at hh

theorem below_six (hT : 0 ≤ T) (ht : T < 6) : index 2 T ≤ 32 := by
  by_contra! hn
  exact ht.not_ge (six_required ((criterion (by decide) hT (n:=32)).mp hn))

theorem graph_thirty_two (hT : 5 ≤ T) (ht : T < 6) : index 2 T = 32 := by
  refine le_antisymm (below_six (by linarith) ht) ?_
  exact powers (r:=2) (m:=5) (by decide) (by simpa using hT)

/-- The least price is the same for every multiplicity from 33 through 64. -/
theorem threshold_six {n : ℕ} (hn : 33 ≤ n) (hu : n ≤ 64) : threshold 2 n = 6 := by
  refine le_antisymm ((threshold_iff (le_refl 2) (by norm_num : (0:ℝ) ≤ 6) n).mpr ?_) ?_
  · have h : index 2 6 = 64 := by simpa using graph_integer 6
    exact hu.trans_eq h.symm
  · obtain ⟨hp,hq⟩ := threshold_min (le_refl 2) n
    by_contra! ht
    have := below_six hp ht
    omega

theorem graph_floor_six (hT : 0 ≤ T) (ht : T ≤ 58/9) :
    index 2 T = 2 ^ ⌊T⌋₊ := by
  rcases le_total T 5 with h|h
  · exact graph_floor_five hT h
  rcases lt_or_ge T 6 with h'|h'
  · have hf : ⌊T⌋₊ = 5 := (Nat.floor_eq_iff hT).mpr (by push_cast; constructor <;> linarith)
    rw [hf,graph_thirty_two h h']
    decide
  have hf : ⌊T⌋₊ = 6 := (Nat.floor_eq_iff hT).mpr (by push_cast; constructor <;> linarith)
  rw [hf]
  exact Split.graph_four_ninths (by simpa using h') (by push_cast;linarith)

theorem Split.first_excess_five_eq : Split.firstExcess 5 = 1 := by
  unfold Split.firstExcess
  rw [threshold_six (by decide) (by decide)]
  norm_num

end
end Flagship.Containers.Routing.Precision.Spectrum

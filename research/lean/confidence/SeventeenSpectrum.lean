import SeventeenSix
import SeventeenSeven
import SeventeenEight
import SplitCapJump
import TraceSixteen

/-!
# Seventeen distinct optimal vertex covers require price five
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T t : ℝ}
variable {f : I → Finset V} {J : Finset I} {m : ℕ}

namespace Split

/-- Below five, every selection of seventeen distinct pure optima is
already focused. No proper restriction survives the descent in level. -/
theorem focus_seventeen (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : J.card = 17) (ht : left W w f T J < 5) : Failure W w f T J 4 := by
  have h := of_optima hw hr hc hi ho
  obtain ⟨m,hm,P,hP,a,_⟩ := h.focus (J:=J) (m:=4) (by norm_num; exact ht)
    (by rw [hn]; decide)
  obtain rfl : m = 4 := le_antisymm hm (a.four_le hw hr hc ho)
  have hs := a.seventeen hw hr hc ho
  have he : P = J := eq_of_subset_of_card_le hP (by omega)
  exact he ▸ a

theorem Failure.impossible_seventeen (a : Failure W w f T J 4)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 17) (hz : left W w f T J < 5) :
    False := by
  have hu (R) (hR : RowAt f J R) : R.card ≤ 7 := by
    have h := a.eight_row hn hR
    have hg : R.card ≠ 8 := a.exclude_eight hw hr hc ho hn hz hR
    omega
  refine a.exclude_six hw hr hc ho hn hz fun R hR => ?_
  have h := hu R hR
  have hg : R.card ≠ 7 := a.exclude_seven hw hr hc ho hn hz hu hR
  omega

/-- Even after removing common purchases, any seventeen distinct
optimal vertex covers have residual price at least five. -/
theorem seventeen_residual (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 16 < J.card) : 5 ≤ left W w f T J := by
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show 17 ≤ J.card from hn)
  have he : left W w f T P ≤ left W w f T J :=
    sub_le_sub_left ((of_optima hw hr hc hi ho).mono (core_anti hP)) _
  by_contra! ht
  have a := focus_seventeen hw hr hc hi ho hp (he.trans_lt ht)
  exact a.impossible_seventeen hw hr hc ho hp (he.trans_lt ht)

end Split

theorem pure_at_most_sixteen (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (ht : T < 5) (J : Finset I) : J.card ≤ 16 := by
  by_contra! hn
  have he : Split.left W w f T J ≤ T := sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  exact ht.not_ge ((Split.seventeen_residual hw hr hc hi ho hn).trans he)

theorem seventeen_price (h : Feasible 2 T 17) : 5 ≤ T := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system h
  by_contra! ht
  have hh := pure_at_most_sixteen hw hr hc hi ho ht univ
  simp at hh

theorem at_most_sixteen (hT : 0 ≤ T) (ht : T < 5) : index 2 T ≤ 16 := by
  by_contra! hn
  exact ht.not_ge (seventeen_price ((criterion (by decide) hT (n:=16)).mp hn))

theorem graph_sixteen (hT : 4 ≤ T) (ht : T < 5) : index 2 T = 16 := by
  refine le_antisymm (at_most_sixteen (by linarith) ht) ?_
  exact powers (r:=2) (m:=4) (by decide) (by simpa using hT)

/-- The curve skips coefficients seventeen through thirty-one. -/
theorem threshold_five {n : ℕ} (hn : 17 ≤ n) (hu : n ≤ 32) : threshold 2 n = 5 := by
  refine le_antisymm ((threshold_iff (le_refl 2) (by norm_num : (0:ℝ) ≤ 5) n).mpr ?_) ?_
  · have h : index 2 5 = 32 := by simpa using graph_integer 5
    exact hu.trans_eq h.symm
  · obtain ⟨hp,hq⟩ := threshold_min (le_refl 2) n
    by_contra! ht
    have := at_most_sixteen hp ht
    omega

theorem graph_floor_five (hT : 0 ≤ T) (ht : T ≤ 5) :
    index 2 T = 2 ^ ⌊T⌋₊ := by
  rcases lt_or_eq_of_le ht with h|rfl
  · rcases le_total T 4 with h₁|h₁
    · exact graph_floor hT h₁
    have hf : ⌊T⌋₊ = 4 := (Nat.floor_eq_iff hT).mpr (by push_cast; constructor <;> linarith)
    rw [hf,graph_sixteen h₁ h]
    decide
  · simpa using graph_integer 5

namespace Split

theorem first_excess_four : firstExcess 4 = 1 := by
  unfold firstExcess
  rw [threshold_five (by decide) (by decide)]
  norm_num

theorem Failure.thirty_three (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) : 32 < J.card := by
  have hh := a.seventeen hw hr hc ho
  have h := seventeen_residual hw hr hc a.fam.inj ho hh
  have hm : 5 ≤ m := by
    have ht : (4:ℝ) < m := by linarith only [a.cap,h]
    exact_mod_cast ht
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (n:=2) (by decide) hm) a.size

/-- Uniform in the price. Multiplicity is counted in the given family. -/
theorem rareRows.eleven (h : rareRows W f J 11) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (hf : Injective f)
    (ho : ∀ i, Pure H W w T (f i)) : J.card ≤ 2^⌊left W w f T J⌋₊ := by
  by_contra! hn
  obtain ⟨_,_,P,hs,a,_⟩ := (of_optima hw hr hc hf ho).focus (Nat.lt_floor_add_one _) hn
  obtain ⟨v,hv,he⟩ := a.above_third ho
  have := a.thirty_three hw hr hc ho
  have := h.restrict hs v hv
  omega

end Split
end
end Flagship.Containers.Routing.Precision.Spectrum

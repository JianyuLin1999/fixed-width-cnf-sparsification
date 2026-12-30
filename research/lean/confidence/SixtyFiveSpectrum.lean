import SixtyFiveExclusion

/-!
# The graph formula through price twenty thirds
-/

namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

namespace Split

/-- The bound is strict, even at the upper endpoint of the interval. -/
theorem sixty_five_residual (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 64 < J.card) : 20/3 < left W w f T J := by
  by_contra! hz
  have h := of_optima hw hr hc hi ho
  obtain ⟨_,_,S,hs,a,_⟩ := h.focus (J:=J) (m:=6)
    (by push_cast;linarith only [hz]) (by norm_num;exact hn)
  have he : left W w f T S ≤ left W w f T J :=
    sub_le_sub_left (h.mono (core_anti hs)) _
  exact a.exclude_thirds hw hr hc ho (he.trans hz) (a.sixty_five hw hr hc ho)

end Split

theorem sixty_five_price (h : Feasible 2 T 65) : 20/3 < T := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system h
  have hv : Split.left W w f T univ ≤ T := sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  exact lt_of_lt_of_le (Split.sixty_five_residual hw hr hc hi ho (by simp)) hv

theorem at_most_sixty_four (hT : 0 ≤ T) (ht : T ≤ 20/3) : index 2 T ≤ 64 := by
  by_contra! hn
  exact ht.not_gt (sixty_five_price ((criterion (by decide) hT (n:=64)).mp hn))

theorem graph_floor_twenty_thirds (hT : 0 ≤ T) (ht : T ≤ 20/3) :
    index 2 T = 2 ^ ⌊T⌋₊ := by
  rcases le_total T 6 with h|h
  · exact graph_floor_six hT (by linarith)
  have hf : ⌊T⌋₊ = 6 := (Nat.floor_eq_iff hT).mpr (by push_cast; constructor <;> linarith)
  rw [hf]
  exact le_antisymm (at_most_sixty_four hT ht) (powers (by decide) (by simpa using h))

theorem Split.first_excess_six : 2/3 < Split.firstExcess 6 := by
  have h : 20/3 < threshold 2 65 := by
    obtain ⟨hp,hq⟩ := threshold_min (le_refl 2) 65
    by_contra! ht
    have := at_most_sixty_four hp ht
    omega
  unfold Split.firstExcess
  change 2/3 < threshold 2 65 - (6:ℕ)
  push_cast
  linarith only [h]

end
end Flagship.Containers.Routing.Precision.Spectrum

import ThirtyThreePair
import ThirtyThreeTrace
import ThirtyThreePure
import ThirtyThreeCorner

/-!
# Thirty-three distinct optimal covers require more than eleven halves
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}

namespace Split

theorem Failure.impossible_thirty_three (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33)
    (hz : left W w f T J ≤ 11/2) : False := by
  obtain ⟨P,R,hP,hR,hd,hp,_,hx,hu⟩ := a.thirty_pair hw hr hc ho hn hz
  obtain ⟨Q,hQ,he⟩ := a.thirty_trace hn hP hR hd hp hx
  have hv (S) (hS : RowAt f Q S) : S.card ≤ 4 := by
    exact a.fam.four_below_three
      (by linarith only [a.fam.price_drop hQ,a.fam.price_drop hS,hu])
  have hm := a.fam.thirty_pure hw hr hc ho hp hu hQ he hv
  obtain ⟨l,hl,hl'⟩ := hQ.some_out
  have he' : l ∈ P \ Q := mem_sdiff.mpr ⟨hl,hl'⟩
  exact a.fam.thirty_corner ho (a.separated.sub hP.sub.1) hu hQ he hv hm he'
    (fun _ => a.thirty_through hn ho hP hR hd hx hQ he he')

theorem thirty_three_residual (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T) (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 32 < J.card) : 11/2 < left W w f T J := by
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show 33 ≤ J.card from hn)
  have h := of_optima hw hr hc hi ho
  have he : left W w f T P ≤ left W w f T J :=
    sub_le_sub_left (h.mono (core_anti hP)) _
  by_contra! hz
  obtain ⟨m,hm,S,hs,a,_⟩ := h.focus (J:=P) (m:=5)
    (by push_cast; linarith only [he,hz]) (by rw [hp]; decide)
  have hk := a.thirty_three hw hr hc ho
  have eq : S = P := eq_of_subset_of_card_le hs (by omega)
  subst S
  have hh := seventeen_residual hw hr hc hi ho (J:=P) (by omega)
  have hm' : (4:ℝ) < m := by linarith only [a.cap,hh]
  have hm'' : 4 < m := by exact_mod_cast hm'
  obtain rfl : m = 5 := by omega
  exact a.impossible_thirty_three hw hr hc ho hp (he.trans hz)

end Split

theorem thirty_three_price (h : Feasible 2 T 33) : 11/2 < T := by
  obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system h
  have hv : Split.left W w f T univ ≤ T := sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  exact lt_of_lt_of_le (Split.thirty_three_residual hw hr hc hi ho (by simp)) hv

theorem at_most_thirty_two (hT : 0 ≤ T) (ht : T ≤ 11/2) : index 2 T ≤ 32 := by
  by_contra! hn
  exact ht.not_gt (thirty_three_price ((criterion (by decide) hT (n:=32)).mp hn))

theorem graph_floor_eleven_halves (hT : 0 ≤ T) (ht : T ≤ 11/2) :
    index 2 T = 2 ^ ⌊T⌋₊ := by
  rcases le_total T 5 with h|h
  · exact graph_floor_five hT h
  have hf : ⌊T⌋₊ = 5 := (Nat.floor_eq_iff hT).mpr (by push_cast; constructor <;> linarith)
  rw [hf]
  exact le_antisymm (at_most_thirty_two hT ht) (powers (by decide) (by simpa using h))

theorem Split.first_excess_five : 1/2 < Split.firstExcess 5 := by
  have h : 11/2 < threshold 2 33 := by
    obtain ⟨hp,hq⟩ := threshold_min (le_refl 2) 33
    by_contra! ht
    have := at_most_thirty_two hp ht
    omega
  unfold Split.firstExcess
  change 1/2 < threshold 2 33 - (5:ℕ)
  push_cast
  linarith only [h]

end
end Flagship.Containers.Routing.Precision.Spectrum

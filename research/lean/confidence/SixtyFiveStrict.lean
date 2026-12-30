import SixtyFiveOctet

/-!
# Strict price above five on twenty-three separated labels
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

theorem Family.twenty_three_separated (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f J) (hn : 23 ≤ J.card) :
    5 < left W w f T J := by
  by_contra! h
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq hn
  have hz : left W w f T P ≤ 5 := (sub_le_sub_left (a.mono (core_anti hP)) _).trans h
  have ne : (P.card : ℝ) = 23 := by rw [hp];norm_num
  have sep := hs.sub hP
  have h₁₁ : rareRows W f P 11 := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    by_contra! hm
    linarith only [a.twelve_separated ho (sep.sub ht.sub.1) hm,a.price_drop ht,hz]
  have h₈ : rareRows W f P 8 := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    have hb : ((omissions f P v).card:ℝ) ≤ 11 := by exact_mod_cast h₁₁ v hv
    have hu := h₁₁.pool a ho ht
    push_cast at hu
    exact (a.count_restriction hw hr hc ho _).trans
      (at_most_eight (a.remaining ht.ne) (by
        linarith only [ne,hb,hu,hz,left_drop (W:=W) (w:=w) (T:=T) ht (le_refl _)]))
  have weight : 15 * mass w (living W f P) ≤ 115 := by
    have hb : mass w (living W f P) * 15 ≤ P.card * left W w f T P := by
      unfold mass
      rw [sum_mul]
      refine le_trans (sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (a.pos v))
        (a.marker_cost P)
      exact_mod_cast (show 15 ≤ P.card - (omissions f P v).card by have := h₈ v hv;omega)
    rw [ne] at hb
    linarith only [hb,hz]
  have h₇ : rareRows W f P 7 := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    by_contra! hm
    have he := le_antisymm (h₈ v hv) hm
    have hu := h₈.pool a ho ht
    rw [he,ne] at hu
    push_cast at hu
    have hh := left_drop (W:=W) (w:=w) (T:=T) ht (le_refl _)
    have hl := a.octet_active ho (sep.sub ht.sub.1) he (by linarith only [hu,hh,hz])
    linarith only [hl,hu,weight,a.living_drop ht]
  have h₅ : rareRows W f P 5 := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    have hu := h₇.drop a ho ht (by decide) (by omega : 3 * 7 ≤ P.card)
    push_cast at hu
    by_contra! hm
    linarith only [hu,hz,a.six_separated ho (sep.sub ht.sub.1) hm]
  have h₂ : rareRows W f P 2 := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    have hu := h₅.drop a ho ht (by decide) (by omega : 4 * 5 ≤ P.card)
    push_cast at hu
    by_contra! hm
    linarith only [hu,hz,a.three_strict ho (sep.sub ht.sub.1) hm]
  obtain ⟨R,ht⟩ := a.exists_row (show 1 < P.card by omega)
  have hu := h₂.drop a ho ht (by decide) (by omega : 7 * 2 ≤ P.card)
  push_cast at hu
  linarith only [hu,hz,a.remaining ht.ne]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

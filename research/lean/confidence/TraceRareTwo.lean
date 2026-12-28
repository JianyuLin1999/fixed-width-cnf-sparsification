import TraceRareParts

/-!
# The sum bound at omission multiplicity two
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q : Finset I} {i j : I} {r q m : ℕ}

private theorem rare_large_budget (hm : 4 ≤ m) : 4*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- The only small case needing a separate estimate is a two-label
empty-trace class among seven labels at level three. -/
private theorem rare_two_budget {n b p : ℕ} (hl : n ≤ 2*m+1) (hn : n ≤ 2^m)
    (hb : 1 < b) (hd : p+1 ≤ m) (hs : b = 2 → 6 ≤ n → 2*p ≤ m) :
    2^p + n ≤ 2^m + b := by
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) hd
  rw [pow_succ] at hp
  by_cases hm : 4 ≤ m
  · have := rare_large_budget hm
    omega
  have he (h : b = 2) (h' : 6 ≤ n) : 2^p ≤ 2 :=
    Nat.pow_le_pow_right (i:=p) (j:=1) (by decide) (by have := hs h h'; omega)
  by_cases h : b = 2 ∧ 6 ≤ n
  · have := he h.1 h.2
    interval_cases m <;> norm_num at * <;> omega
  interval_cases m <;> norm_num at * <;> omega

theorem rareRows.only_empty (h : rareRows W f J 2)
    (hw : ∀ v, 0 < w v) (hf : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) :
    P = emptyTrace W f J i := by
  by_contra hn
  obtain ⟨Q,hQ,_,hs⟩ := rare_trace_row hw hf ho hi hp hn hb
  have := h.row ho hQ
  have := card_lt_card hs
  omega

/-- The empty-trace class may have spare capacity, but cannot use more
than the parent budget after charging all other labels individually. -/
theorem rareRows.empty_budget (h : rareRows W f J 2)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hi : i ∈ J) (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) :
    2^⌊left W w f T P⌋₊ + J.card ≤ 2^⌊left W w f T J⌋₊ + P.card := by
  have a := of_optima hw hr hc hf ho
  have hs := (traceParts_info hp).2.1
  have h₄ : rareRows W f J 4 := fun v hv => (h v hv).trans (by decide)
  refine rare_two_budget ?_ (h₄.four hw hr hc hf ho) hb ?_ ?_
  · have h₁ := h.two_price a ho (hb.trans_le (card_le_card hs))
    have h₂ : J.card < 2 * ⌊left W w f T J⌋₊ + 2 := by
      exact_mod_cast (show (J.card:ℝ) < 2 * (⌊left W w f T J⌋₊ : ℝ) + 2 by
        linarith only [h₁,Nat.lt_floor_add_one (left W w f T J)])
    omega
  · apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add (Nat.floor_le (a.remaining (traceParts_info hp).1)) le_rfl).trans
      (a.rare_inside ho hp hb hi hs)
  intro he hn
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h.pair a ho hs he (by decide) hn,Nat.floor_le (a.remaining (traceParts_info hp).1)]

/-- For every reference, the trace capacities add up to at most the
parent capacity when no varying vertex is omitted by three labels. -/
theorem rareRows.two (h : rareRows W f J 2)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hf : Injective f) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ := by
  let S := traceParts W f J i
  let c := fun P => (2 : ℕ)^⌊left W w f T P⌋₊
  have hs (P) (hp : P ∈ S) (hn : ¬ 1 < P.card) : c P = P.card := by
    have ht := card_pos.mpr (traceParts_info hp).1
    have he : P.card = 1 := by omega
    simp [c,rare_single_price ho he,he]
  have ht : ∑ P ∈ S, P.card = J.card := traceParts_sum W f J i
  change ∑ P ∈ S, c P ≤ _
  by_cases hx : ∃ P ∈ S, 1 < P.card
  · obtain ⟨P,hp,hb⟩ := hx
    have he : ∑ Q ∈ S.erase P, c Q = ∑ Q ∈ S.erase P, Q.card := by
      refine sum_congr rfl fun Q hQ => ?_
      obtain ⟨hne,hq⟩ := mem_erase.mp hQ
      exact hs Q hq fun hh => hne ((h.only_empty hw hf ho hi hq hh).trans
        (h.only_empty hw hf ho hi hp hb).symm)
    have hh : c P + J.card ≤ 2^⌊left W w f T J⌋₊ + P.card := h.empty_budget hw hr hc hf ho hi hp hb
    rw [← add_sum_erase S c hp,he]
    have := (add_sum_erase S card hp).trans ht
    omega
  push Not at hx
  rw [sum_congr rfl (fun P hp => hs P hp (not_lt.mpr (hx P hp))),ht]
  have h₄ : rareRows W f J 4 := fun v hv => (h v hv).trans (by decide)
  exact h₄.four hw hr hc hf ho

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

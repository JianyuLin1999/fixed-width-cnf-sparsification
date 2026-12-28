import TraceRareTwo

/-!
# Costs per label and the class with empty trace
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q : Finset I} {i j : I} {r q m : ℕ}

/-- Three labels cost two units: either a nontrivial row costs one unit
inside and one outside, or all rows are singletons. -/
theorem Family.rare_three_price (a : Family W w f T) (hj : 2 < J.card) :
    2 ≤ left W w f T J := by
  by_cases hh : ∃ P, RowAt f J P ∧ 1 < P.card
  · obtain ⟨P,hp,hb⟩ := hh
    linarith only [a.price_drop hp,a.joint_price hb]
  push Not at hh
  obtain ⟨P,hp⟩ := a.exists_row (by omega : 1 < J.card)
  have he : (J.card : ℝ) ≤ P.card + extra W w f J P * 1 :=
    a.cover hp fun Q hQ _ => by exact_mod_cast hh Q hQ
  have ht : (P.card : ℝ) ≤ 1 := by exact_mod_cast hh P hp
  have h₃ : 3 ≤ (J.card : ℝ) := by exact_mod_cast (show 3 ≤ J.card by omega)
  linarith only [he,ht,h₃,a.remaining hp.ne,left_drop (W:=W) (w:=w) (T:=T) hp (le_refl _)]

theorem rareRows.level (h : rareRows W f J r) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hr : 0 < r) (hq : q * r ≤ J.card)
    (hn : ¬ rareRows W f J 2) : q+1 ≤ ⌊left W w f T J⌋₊ := by
  unfold rareRows at hn
  push Not at hn
  obtain ⟨v,hv,he⟩ := hn
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [h.drop a ho (mem_filter.mp hv).2 hr hq,a.rare_three_price he]

/-- Scale by 2^(q+1). A class with nonempty trace costs at most one
parent capacity per label on this scale. -/
theorem rareRows.per_label (h : rareRows W f J r) (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hr : 0 < r) (hq : q * r ≤ J.card) (hm : q+1 ≤ ⌊left W w f T J⌋₊)
    (hp : P ∈ traceParts W f J i) (he : 1 < P.card → P ≠ emptyTrace W f J i) :
    2^(q+1) * 2^⌊left W w f T P⌋₊ ≤ P.card * 2^⌊left W w f T J⌋₊ := by
  by_cases hb : 1 < P.card
  · have hd := h.nonempty_drop a hw ho hi hr hq hp (he hb) hb
    have hc : q + ⌊left W w f T P⌋₊ ≤ ⌊left W w f T J⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_add]
      linarith only [hd,Nat.floor_le (a.remaining (traceParts_info hp).1)]
    rw [pow_succ,mul_comm (2^q),mul_assoc,←pow_add]
    exact Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) hc)
  have ht := card_pos.mpr (traceParts_info hp).1
  have hh : P.card = 1 := by omega
  simp only [rare_single_price ho hh,hh,Nat.floor_zero,pow_zero,mul_one,one_mul]
  exact Nat.pow_le_pow_right (by decide) hm

/-- A nonsingleton class fits in half the parent budget. For a pair,
a factor four follows as soon as q is at least three and the parent
price reaches four. -/
theorem rareRows.exception (h : rareRows W f J r) (a : Family W w f T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (hr : 0 < r) (hq : q * r ≤ J.card) (hm : q+1 ≤ ⌊left W w f T J⌋₊)
    (h₃ : 3 ≤ q) (hp : P ∈ traceParts W f J i) (hb : 1 < P.card) :
    2 * 2^⌊left W w f T P⌋₊ ≤ 2^⌊left W w f T J⌋₊ ∧
    (P.card = 2 → 4 * 2^⌊left W w f T P⌋₊ ≤ 2^⌊left W w f T J⌋₊) := by
  obtain ⟨hn,hs,_⟩ := traceParts_info hp
  have ht := Nat.floor_le (a.remaining hn)
  constructor
  · rw [mul_comm,←pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add ht le_rfl).trans (a.rare_inside ho hp hb hi hs)
  intro he
  have hh := h.pair a ho hs he hr ((Nat.mul_le_mul_right r h₃).trans hq)
  have hc : 2 * ⌊left W w f T P⌋₊ ≤ ⌊left W w f T J⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [ht,hh]
  rw [show (4:ℕ) = 2^2 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

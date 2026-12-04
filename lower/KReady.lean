import KThin
import KSample
import KPrefixPiece
import KScale
import Visibility

/-! One common block, chosen before the repetition count or the output.
The good-test bound and uniformity over all tests are obtained internally. -/
namespace ExactWidth.Hard
open Finset Filter Phase9.LocalBarrier FixedWidthKernel.Scale
open scoped Classical

abbrev V (k u : ℕ) := Fin (height k u)
abbrev quota (k u : ℕ) := (height k u)^(k-1)*u
abbrev draws (k u : ℕ) := u*quota k u
noncomputable abbrev fraction (k u : ℕ) : ℝ := (k:ℝ)/((k-1:ℕ)* (u:ℝ))

def Ready (k u : ℕ) : Prop :=
  ∃ R H : Finset (Finset (V k u)),
    R ⊆ level (k*u) ∧ R.Nonempty ∧ (k-1)*draws k u ≤ k*R.card ∧ R.card ≤ draws k u ∧
    (∀ e∈H, e.card=k) ∧ (∀ v, ∃ e∈H,v∈e) ∧ (∀ Z∈R,∀ e∈H,¬e⊆Z) ∧
    (height k u).choose k ≤ 2*H.card ∧ ExactWidth.Prefix.Sample k R (fraction k u)

theorem eventually_ready (k : ℕ) (hk : 2≤k) : ∀ᶠ u : ℕ in atTop, Ready k u := by
  classical
  filter_upwards [FixedWidthKernel.Thin.eventually_thin k hk, ExactWidth.Sample.eventually_sample k hk,
    eventually_ge_atTop k] with u thin sampled hu
  obtain ⟨R₀,H₀,layer,size,width,dense,safe,emp⟩ := sampled
  have up : 0 < u := by omega
  have pow : u ≤ height k u := by
    simpa only [height,pow_one] using (Nat.pow_le_pow_right up (show 1≤k+12 by omega))
  have Tpos := Nat.choose_pos (hu.trans pow)
  have den0 : (height k u).choose k ≤ 2*H₀.card := dense
  obtain ⟨H,R,incl,sub,mass,edges,legal,visible⟩ :=
    ExactSparsification.Visibility.visible_extension k hk H₀ R₀
      (card_pos.mp (show 0<H₀.card by omega)) width safe
  have s0 : R₀.card=draws k u := size
  rw [s0] at mass
  have qpos : 0<quota k u := by dsimp [quota,height]; positivity
  have Mpos : 0<draws k u := Nat.mul_pos up qpos
  have kp : 0<k-1 := by omega
  have keep : R.Nonempty := by
    apply card_pos.mp
    have := Nat.mul_pos kp Mpos
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, Nat.mul_zero] at mass
    omega
  refine ⟨R,H,sub.trans layer,keep,mass,(card_le_card sub).trans s0.le,edges,visible,legal,
    dense.trans (Nat.mul_le_mul_left _ (card_le_card incl)),?_⟩
  intro K N valid good
  have lim := emp K N (fun P hp => ⟨(valid P hp).1,(valid P hp).2.1⟩)
    (thin K N valid good)
  have frag : (R.filter (survives K N)).card ≤ quota k u :=
    (card_le_card (filter_subset_filter _ sub)).trans (Nat.le_of_lt lim)
  let Q := (quota k u : ℝ)
  let U := (u:ℝ)
  let D := ((k-1:ℕ):ℝ)
  have num : D*(U*Q) ≤ (k:ℝ)*R.card := by dsimp only [D,U,Q]; exact_mod_cast (show (k-1)*(u*quota k u) ≤ k*R.card from mass)
  have den : 0<D*U := mul_pos (by dsimp only [D]; exact_mod_cast kp) (by dsimp only [U]; exact_mod_cast up)
  have price : Q ≤ (k:ℝ)/(D*U)*R.card := by
    rw [div_mul_eq_mul_div]; apply (le_div_iff₀ den).2
    linarith only [num]
  exact (show ((R.filter (survives K N)).card:ℝ)≤Q by dsimp only [Q]; exact_mod_cast frag).trans price

end ExactWidth.Hard

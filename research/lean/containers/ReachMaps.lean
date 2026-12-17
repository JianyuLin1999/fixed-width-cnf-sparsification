import ReachRoute

/-!
# Simultaneous integer-cover containers at sampled local scale
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}


namespace Reach



theorem maps (hj : 10 ≤ j) (hn : Near H L) (hs : Ready L j l q)
    (hr : ∀ E ∈ H, E.card ≤ r) (hr' : 1 ≤ r) (hl : min r (2^j) < 2^l)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 4)
    (hk : 4*scale j l ≤ κ) (W : Finset V) : Maps H W q δ κ := by
  let t := scale j l * q
  rcases le_or_gt δ (4*t) with h|h
  · exact trivial_maps hq.le hd (h.trans (by unfold t;rw [←mul_assoc]
                                             exact mul_le_mul_of_nonneg_right hk hq.le)) H W
  have hl' : 1 ≤ l := by
    by_contra! h₁
    rw [show l = 0 by omega,pow_zero] at hl
    exact (not_le.mpr hl) (le_min hr' Nat.one_le_two_pow)
  have ht : 0 < t := mul_pos (lt_of_lt_of_le (by norm_num) (scale_min hj hl')) hq
  have ht' : t ≤ 1 := by linarith
  have ho : 0 < odds t := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have he : Real.log (1+odds t) = t := by rw [odds,add_sub_cancel,Real.log_exp]
  have hyp : ∀ (U : Finset V) (A : Graph V), Near A L → ranked A U r →
      loss (odds t) A U ≤ δ/4 * Real.log (1+odds t) * U.card → Costs q δ A U := by
    intro U A hn' ha hu
    obtain ⟨G,hg,hc⟩ := price hj hn' hs ha hr' hl hq le_rfl ht'
    rw [he] at hu
    refine ⟨G,hg,le_of_mul_le_mul_left ?_ ht⟩
    exact hc.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*q)).trans_eq (by ring))
  obtain ⟨f,g,hh⟩ := route ho hq.le hd.le (by linarith : δ/4 ≤ 1) hn hyp hr
    (disjoint_empty_left W) (b:=t*W.card) (by simpa using initial ht.le H W)
  refine ⟨f,g,fun I hi hi' => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hh I hi' (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂,by simpa using h₃,(le_div_iff₀ hd).mpr ?_,h₅⟩
  unfold t at h₄
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hq.le)
    (Nat.cast_nonneg (α:=ℝ) W.card)]

theorem cube_maps (hi : 48 ≤ i) (hn : Near H L) (hv : 1+L*q ≤ 2^i)
    (hq : 0 < q) (hd : 0 < δ) (hd' : δ ≤ 4) (W : Finset V) :
    Maps H W q δ (2^21 * (i:ℝ)^3) := by
  have hr : ∀ E ∈ H, E.card ≤ L+1 := by
    intro E he
    rcases E.eq_empty_or_nonempty with h|⟨v,hv'⟩
    · simp [h]
    obtain ⟨U,hu,hu'⟩ := hn v
    exact (card_le_card (hu' E he hv')).trans (hu.trans (Nat.le_succ _))
  have hl : min (L+1) (2^(2*i)) < 2^(2*i+1) := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [pow_succ]
    have := Nat.one_le_two_pow (n:=2*i)
    omega
  exact maps (by omega) hn (ready hi le_rfl hv) hr (by omega) hl hq hd hd'
    (by linarith [scale_cube hi le_rfl]) W


end Reach
end Sprinkle

end
end Flagship.Containers.Routing

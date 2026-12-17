import ThetaMass

/-!
# An interval where the coefficient one fails for all assignments
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

namespace Seven
variable {J : site → Graph site}

theorem derivative_gap (hj : Points world net J) :
    instant net world time + 6/10000 < pressure world time J := by
  linarith [price hj,instant_small]

theorem interval_gap :
    ∃ t > time, ∀ J, Points world net J →
      loss (odds t) net world - loss (odds time) net world <
      (t-time) * pressure world time J := by
  have h := loss_rate (fun E he => (net_rank E he).1) time_pos world
  have ht := h.tendsto_slope_zero_right.eventually_lt_const instant_small
  have hn : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,h'⟩ := (hn.and ht).exists
  refine ⟨time + x,by linarith,fun J hj => ?_⟩
  rw [smul_eq_mul,←div_eq_inv_mul] at h'
  have h'' := (div_lt_iff₀ hx).mp h'
  rw [add_sub_cancel_left]
  exact h''.trans (by linarith [mul_le_mul_of_nonneg_left (price hj) hx.le])

theorem lifted_gap (hm : 0 < m)
    (h : ∀ J, Points world net J →
      loss (odds t) net world - loss (odds time) net world <
      (t-time) * pressure world time J) (ht : time < t)
    {K : site × Fin m → Graph (site × Fin m)}
    (hk : Points (world ×ˢ univ) (blow net m) K) :
    loss (odds (t/m)) (blow net m) (world ×ˢ univ) -
      loss (odds (time/m)) (blow net m) (world ×ˢ univ) <
      (t/m-time/m) * pressure (world ×ˢ univ) (time/m) K := by
  have hp : 0 < time / m := div_pos time_pos (Nat.cast_pos.mpr hm)
  obtain ⟨J,hj,hu⟩ := fall_back hm hp.le hk
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)] at hu
  rw [odds,odds,preserve hm,preserve hm]
  refine (h J hj).trans_le ?_
  rw [← sub_div]
  refine le_trans (b:= (t-time)/m * (m * pressure world time J)) ?_
    (mul_le_mul_of_nonneg_left hu (by have := sub_pos.mpr ht; positivity))
  exact le_of_eq (by field_simp)

end Seven

theorem small_rate_gap :
    ∃ d : ℝ, 1 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (W : Finset (Fin 7 × Fin m))
      (H : Graph (Fin 7 × Fin m)) (a : ℝ), ranked H W 2 ∧ 0 < a ∧ a < ε ∧
        ∀ J, Points W H J → loss (odds (d*a)) H W - loss (odds a) H W <
          (d*a-a) * pressure W a J := by
  obtain ⟨t,ht,hh⟩ := Seven.interval_gap
  have hp := Seven.time_pos
  refine ⟨t / Seven.time, (one_lt_div hp).mpr ht, fun ε he => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (Seven.time / ε)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hb : ranked (blow Seven.net m) (Seven.world ×ˢ univ) 2 :=
    fun _ h => within h Seven.net_rank
  refine ⟨m,_,_,Seven.time/m,hb,by positivity,?_,?_⟩
  · rw [div_lt_iff₀ hm',mul_comm]
    exact (div_lt_iff₀ he).mp hm
  intro J hj
  rw [show t / Seven.time * (Seven.time/m) = t/m by field_simp]
  exact Seven.lifted_gap (Nat.cast_pos.mp hm') hh ht hj




end
end Flagship.Containers.Routing

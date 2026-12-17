import LiftInduce

/-!
# The largest deletion size needs only the qualitative clique-factor theorem
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem below_deleted (hΔ : 2 ≤ Δ) (he : 0 < ε) (hx : 0 < x) (hx' : x < 1) :
    ∃ y : ℝ, 0 < y ∧ ∀ᶠ n : ℕ in atTop,
      (1+y) * critical (n-oneSize n (Δ+1) x) Δ ≤ firstRate n Δ (ε/2) := by
  let w := ε/2/2
  have hw : 0 < w := by unfold w; positivity
  let b := (Δ+1).choose 2
  have hb : 0 < b := Nat.choose_pos (by omega)
  let c := (1+w/2)^((b:ℝ)⁻¹)
  have hc : 1 < c := Real.one_lt_rpow (by linarith) (by positivity)
  obtain ⟨a,ha,_,ha'⟩ := small_fraction hw hΔ
  have hd : 0 < Δ+1 := by omega
  refine ⟨c-1,by linarith,?_⟩
  filter_upwards [chunk_small hx hd hx' ha,chunk_residue hx hd hx',
    eventually_ge_atTop (2*(Δ+1))] with n hn hk hh
  have hv : Δ+1 ≤ n-oneSize n (Δ+1) x := by
    have := Nat.le_mul_of_pos_right (oneSize n (Δ+1) x) hd
    have := hk.1
    omega
  have h : 0 < n-oneSize n (Δ+1) x := by omega
  rw [show 1+(c-1) = c by ring]
  change c * _ ≤ (1+w)*critical n Δ
  apply (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (crit_nn h _))
    (mul_nonneg (by positivity) (crit_nn (by omega) _)) hb.ne').mp
  rw [mul_pow,mul_pow,show c^b = 1+w/2 from
    Real.rpow_inv_natCast_pow (by positivity) hb.ne']
  unfold b
  rw [crit_pow h hΔ,crit_pow (by omega) hΔ]
  refine (threshold_after (by omega) hv hn ha hw ha').trans ?_
  have h₁ : 1 ≤ (Δ+1).choose 2 := hb
  exact mul_le_mul_of_nonneg_right
    (by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 1+w) h₁)
    (mean_nn (by omega) _)

theorem big_trial (hΔ : 2 ≤ Δ) (he : 0 < ε) (hx : 0 < x) (hx' : x < 1)
    (hc : CliqueInput Δ) (hz : 0 < z) :
    ∀ᶠ n : ℕ in atTop, ∀ U ∈ layer n (oneSize n (Δ+1) x),
      coin (pairs n) (firstRate n Δ (ε/2)) (fun G => mark (¬available G (Δ+1) U)) ≤ z := by
  have hd : 0 < Δ+1 := by omega
  obtain ⟨y,hy,hu⟩ := below_deleted hΔ he hx hx'
  obtain ⟨N,hN⟩ := (hc _ hy _ hz).exists_forall_of_atTop
  filter_upwards [hu,chunk_residue hx hd hx',eventually_ge_atTop (2*(N+1)),
    couple_rates hΔ (half_pos he) hx hx] with n hm hk hn hh
  have hm' : N+1 ≤ n-oneSize n (Δ+1) x := by
    have := Nat.le_mul_of_pos_right (oneSize n (Δ+1) x) hd
    have := hk.1
    omega
  obtain ⟨t,ht⟩ := hk.2
  have hv : Δ+1 ∣ n-oneSize n (Δ+1) x := ⟨t,by rw [mul_comm];omega⟩
  intro U hu
  refine le_trans (from_factor hh.1 hh.2.1 (mem_powersetCard.mp hu).2 _) (le_trans ?_
    (hN _ (by omega) hv))
  refine coin_decreasing (mul_nonneg (by positivity) (crit_nn (by omega) _)) hm hh.2.1 ?_ _
  intro G H h
  refine mark_order (mt ?_)
  rintro ⟨M,hM,hN⟩
  exact ⟨M,⟨hM.1,hM.2.trans h⟩,hN⟩


end
end Flagship.Containers.Routing.Universality.Pivot

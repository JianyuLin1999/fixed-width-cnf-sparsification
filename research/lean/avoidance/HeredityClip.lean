import HeredityAverage

/-!
# Clipping the price, including when the starting loss is large
-/
namespace Flagship.Containers.Routing.Sprinkle.Heredity
open Finset Function Fragments Reach Universality.Pivot
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S E F U T : Finset V}
variable {q p K x y t a δ b u c z M R : ℝ} {m k n r i h s l j d : ℕ}


def Goal (H : Graph V) (W : Finset V) (t p q M b : ℝ) :=
  ∃ G, Covers G H ∧ min (M*(q/p)) (bill q G) ≤ b*(q/p)*D H W t ∅

theorem clip_add (hq : 0 ≤ q) (hb : Heavy q (bill q G) H)
    (hA : Covers (B ∪ A) H) (hl : min M (bill q A) ≤ b) :
    min M (bill q G) ≤ bill q B + b := by
  rcases min_le_iff.mp hl with h|h
  · have hn : 0 ≤ bill q B := by
      rw [bill_sum]; exact sum_nonneg fun F _ => pow_nonneg hq _
    exact (min_le_left ..).trans (h.trans (le_add_of_nonneg_left hn))
  · exact (min_le_right ..).trans ((hb _ hA).trans ((subadd (fun _ => hq) _ _).trans
      (add_le_add le_rfl h)))

theorem charge_step (ht : 0 < t) (ht' : t ≤ 1) (hj : 6 ≤ j) (hk : j ≤ k)
    (hq : 0 ≤ q) (hu : q ≤ t) (ha : 512*q ≤ a) (hp : 0 < p)
    (hm : k-s = drops k j) (hd : 64*(M+4*k*j) ≤ 2^j) (hr : ranked H W k)
    (hZ : 32*(k+1:ℝ)*(M+4*k*j+1) ≤ 2^j) (hz : 32 ≤ (2:ℝ)^j)
    (hb : 1 ≤ b)
    (ih : ∀ A : Graph V, ranked A W s → Goal A W t p q M b)
    (hh : (1/2:ℝ)^k * (q/t) + b*(q/p)*(1+1/(8*2^j)) ≤ c*(q/p)) :
    Goal H W ((↑(4*j:ℕ):ℝ)*a+t) p q M c := by
  obtain ⟨G,hg,hmin⟩ := optimum hr.base q
  have hb₀ : 0 < b := by linarith
  have ha₀ : 0 ≤ a := by linarith
  let b' := b * (q/p) * (1+1/(8*2^j))
  have hb' : 0 ≤ b' := by unfold b';positivity
  have hv := clipped_average ht ht' hj hk hq hu ha hm hd hr
  refine ⟨G,hg,(mean_transfer (w:=min (M*(q/p)) (bill q G)) (b:=b')
    ht.le (by omega) ha₀ hr.base (by positivity) ?_ hv).trans
      (mul_le_mul_of_nonneg_right hh (D_nn (by positivity) hr.base.empty_ok W))⟩
  intro X hx
  have hn := D_nn ht.le hx W
  unfold unpaid
  split
  next hj' =>
    obtain ⟨A,hA,hc⟩ := ih _ (rare_rank H W X t (cutoff j) s)
    apply clip_add hq hmin (upgrade hx hA)
    have hs : s ≤ k := by unfold drops at hm;omega
    have hD : 32*(s+1:ℝ)*(D H W t X+4*s*j+1) ≤ 2^j := by
      apply le_trans _ hZ
      gcongr
    have hs' := at_scale ht.le hx hz rfl hD
    exact hc.trans ((mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ b*(q/p))).trans_eq
      (by unfold b';ring))
  next hj' =>
    rw [zero_add]
    refine (min_le_left ..).trans ?_
    have hh' : q/p ≤ b' := by
      unfold b'
      refine (le_mul_of_one_le_left (by positivity : 0 ≤ q/p) hb).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    exact (mul_le_mul_of_nonneg_right (le_of_not_ge hj') (by positivity : 0 ≤ q/p)).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hh' hn))

end
end Flagship.Containers.Routing.Sprinkle.Heredity

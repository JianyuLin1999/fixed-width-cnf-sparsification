import SupplyMaps

/-!
# A capped cover cost and the probability of seeing one edge
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


def hit (W : Finset V) (a : ℝ) (H : Graph V) : ℝ :=
  1 - law W a (okay H)

omit [DecidableEq V] in
theorem hit_nonneg (ha : 0 ≤ a) (W : Finset V) (H : Graph V) :
    0 ≤ hit W a H := by
  have hu : law W a (okay H) ≤ law W a (fun _ => 1) := by
    exact law_mono ha fun X _ => by unfold okay; split <;> norm_num
  rw [law_const] at hu
  exact sub_nonneg.mpr hu

theorem threshold_loss (hk : 0 < k) (hr : ranked H W r) (hk' : r < 2^k)
    (hq : 0 ≤ q) (ha : 4096*k*q ≤ a) (hh : Heavy q (1/2) H) :
    (k:ℝ) ≤ loss (odds a) H W := by
  have hk₁ : 0 < (k:ℝ) := by positivity
  have ht : 1024*q ≤ a/(4*k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm := exponential (by decide : 0 < 1) hq ht (fun E he => (hr E he).1)
    (4*k) (base_certificate hr hk' hh)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_one,
    mul_div_cancel₀ _ (by positivity : (4:ℝ)*k ≠ 0)] at hm
  exact le_trans (by nlinarith [Real.log_two_gt_d9]) hm

/-- No restriction on the size of the ground set or the minimum cost. -/
theorem capped_loss (hk : 0 < k) (hr : ranked H W r) (hk' : r < 2^k)
    (hq : 0 ≤ q) (ha : 4096*k*q ≤ a) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hh : Heavy q y H) : k*y ≤ loss (odds a) H W := by
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  rcases hy.eq_or_lt with hp|hp
  · rw [←hp,mul_zero]
    exact nonneg_loss ha₀ hr.base
  rcases le_or_gt (1/2:ℝ) y with hs|hs
  · refine (mul_le_of_le_one_right (Nat.cast_nonneg k) hy').trans
      (threshold_loss hk hr hk' hq ha ?_)
    exact fun G hg => hs.trans (hh G hg)
  let m := ⌈1 / (2*y)⌉₊
  have hmp : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm : 1/(2*y) ≤ (m:ℝ) := Nat.le_ceil _
  have hM : (m:ℝ) < 1/(2*y) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₁ : 1/2 ≤ (m:ℝ)*y := by linarith [(div_le_iff₀ (by positivity)).mp hm]
  have hm₂ : (m:ℝ)*y ≤ 1 := by
    have hx : (m:ℝ)-1 < 1/(2*y) := by linarith
    linarith [(lt_div_iff₀ (by positivity)).mp hx]
  let K : Finset (Fin m) := univ
  have hc : K.card = m := by simp [K]
  have hu := many_heavy hr K hq hh
  rw [hc] at hu
  have ht := threshold_loss hk (many_rank hr K) hk' hq ha
    (fun G hg => hm₁.trans (hu G hg))
  rw [many_loss hr K (odds_nonneg ha₀),hc] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  calc
    _ = (k:ℝ)*(m*y) := by ring
    _ ≤ k := mul_le_of_le_one_right (by positivity) hm₂
    _ ≤ _ := ht




def chance (a : ℝ) := 1 - Real.exp (-a)

theorem chance_pos (ha : 0 < a) : 0 < chance a :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem chance_nn (ha : 0 ≤ a) : 0 ≤ chance a :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem capped_hit (hk : 0 < k) (hr : ranked H W r) (hk' : r < 2^k)
    (hq : 0 ≤ q) (ha : 4096*k*q ≤ a) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hh : Heavy q y H) : chance k * y ≤ hit W a H := by
  have hL := capped_loss hk hr hk' hq ha hy hy' hh
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  obtain ⟨hp,he⟩ := log_okay (fun E hx => (hr E hx).1) ha₀ W
  have h₁ := convexOn_exp.2 (Set.mem_univ (-(k:ℝ))) (Set.mem_univ 0)
    hy (sub_nonneg.mpr hy') (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h₁
  have h₂ : Real.log (law W a (okay H)) ≤ y * (-(k:ℝ)) := by linarith
  have h₃ := (Real.exp_le_exp.mpr h₂).trans h₁
  rw [Real.exp_log hp] at h₃
  unfold chance hit
  linarith

end
end Flagship.Containers.Routing

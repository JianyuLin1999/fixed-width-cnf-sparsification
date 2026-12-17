import ResponseIntegral

/-!
# Integral covers for unbounded-depth matroid formulas
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {L : ℕ → Finset V} {D : Finset ℕ} {σ : Finset ℕ → Prop} {o : ℕ → ℕ}
  {Q : ℕ → Finset V → Prop} {P : Finset V → Prop} {T : Finset V}
  {w : ℕ → ℝ} {J : ℕ → Finset V → Finset V} {F : Finset V → Finset V}

theorem gate_price (h : MatModel H W) (hr : ranked H W r) (hk : 0 < k) (hR : r ≤ 2^k)
    (hq : 0 < q) (ha : 4096*k*q ≤ a) (ht : a < t) :
    ∃ G, Covers G H ∧
      (t-a) * chance k * bill q G ≤ q * (loss (odds t) H W - loss (odds a) H W) := by
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨J,hj,hu⟩ := gate_interval h hb (lt_of_lt_of_le (by positivity) ha) ht
  obtain ⟨G,hg,hc⟩ := pressure_price hk hr hR hq ha hj
  refine ⟨G,hg,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.le)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu hq.le

theorem gate_comparison (h : MatModel H W) (hr : ranked H W r) (hr' : 2 ≤ r)
    (hq : 0 < q) (hp : 49152 * Real.log r * q ≤ p) :
    ∃ G, Covers G H ∧ p * bill q G ≤ 4 * q * loss (odds p) H W := by
  obtain ⟨k,hk,hu,hl⟩ := dyadic_rank hr'
  have hk₀ : 0 < k := by omega
  have hh : 4096*k*q ≤ p/2 := by linarith [mul_le_mul_of_nonneg_right hl hq.le]
  have hp₀ : 0 < p/2 := lt_of_lt_of_le (by positivity) hh
  have hb : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨G,hg,hc⟩ := gate_price h hr hk₀ hu hq hh (show p/2 < p by linarith)
  have hk₁ : 1/2 ≤ chance k := by
    have h₁ : (4:ℝ) ≤ k := by exact_mod_cast hk
    rw [chance,Real.exp_neg,le_sub_comm,←one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp k]
  have hw : 0 ≤ bill q G := by
    rw [bill_sum]
    exact sum_nonneg fun i _ => by positivity
  have hl' := mul_nonneg hq.le (loss_positive_base hb hp₀.le)
  refine ⟨G,hg,?_⟩
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk₁
    (show 0 ≤ p-p/2 by linarith)) hw]


end
end Flagship.Containers.Routing

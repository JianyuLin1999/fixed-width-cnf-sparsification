import TrimCount

/-!
# The exact dictionary converse up to the first graph transition
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k w : ℕ} {A d b γ α ε : ℝ} {err : ℕ → ℝ} {M p : ℕ → ℕ}

def boundary (k : ℕ) : ℝ := (k:ℝ)^(((k-1:ℕ):ℝ)⁻¹)

theorem boundary_pow (hk : 2 ≤ k) : boundary k ^ (k-1) = (k:ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem boundary_gt (hk : 2 ≤ k) : 1 < boundary k := by
  have h : 1 < (k:ℝ) := by exact_mod_cast (by omega : 1 < k)
  have h' : 0 < k-1 := by omega
  exact Real.one_lt_rpow h (by positivity)

theorem boundary_le (hk : 2 ≤ k) : boundary k ≤ 2 := by
  have h : k ≤ 2^(k-1) := by have := Nat.lt_two_pow_self (n:=k-1); omega
  by_contra! hh
  have hp := pow_lt_pow_left₀ hh (by norm_num) (show k-1 ≠ 0 by omega)
  rw [boundary_pow hk] at hp
  exact hp.not_ge (by exact_mod_cast h)

theorem boundary_two : boundary 2 = 2 := by norm_num [boundary]

theorem below (hk : 2 ≤ k) (hg : 0 ≤ γ) (hb : γ < boundary k) : γ ^ (k-1) < (k:ℝ) :=
  (pow_lt_pow_left₀ hb hg (by omega : k-1 ≠ 0)).trans_eq (boundary_pow hk)

def cost (k : ℕ) (α b : ℝ) := Real.exp (-(k:ℝ)*(α/b))

theorem cost_le (k : ℕ) (ha : 0 ≤ α) (hb : 0 ≤ b) : cost k α b ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) (div_nonneg ha hb))

def Lower (k : ℕ) (M : ℕ → ℕ) (err : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ∀ n, Dictionary n,
    (∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (2:ℝ)^((d-ε)*n.choose k)) →
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (err n))) atTop (𝓝 0)

theorem Lower.projected (h : Lower k M err d) (hk : 2 ≤ k) (hw : 2 ≤ w)
    (he : 0 < ε) (hb : ProjectedDictionary.Small k w p (d-ε)) :
    Tendsto (fun n => prob (successes (edges n k) (ProjectedDictionary.dict n w (p n))
      (M n) (err n))) atTop (𝓝 0) := by
  apply h (ε/2) (by positivity)
  apply ProjectedDictionary.budget hk hw (by positivity)
  rwa [show d-2*(ε/2) = d-ε by ring]

theorem from_layers (hk : 2 ≤ k) (ha : 0 ≤ α) (hroom : Room k α)
    (hb : 1 < b) (hb' : b ≤ boundary k)
    (ht : ∀ γ, 1 < γ → γ < b → ∀ A, α < A → Tiny k γ A err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Lower k M err (cost k α b) := by
  intro ε he D hD
  have hb₀ : 0 < b := by linarith
  obtain ⟨_,C,h₁,h₂,hC⟩ := choose_slack k (α/b) he
  have hc := (div_nonneg ha hb₀.le).trans_lt (h₁.trans h₂)
  have hac := (div_lt_iff₀ hb₀).mp (h₁.trans h₂)
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (max_lt hb
    ((div_lt_iff₀ hc).mpr (show α < b*C by linarith)))
  obtain ⟨hg,hgc⟩ := max_lt_iff.mp hγ
  obtain ⟨η,hη,hη'⟩ := hroom.slack
  obtain ⟨A,hA,hA'⟩ := exists_between (lt_min (show α < C*γ by linarith [(div_lt_iff₀ hc).mp hgc])
    (show α < α+η by linarith))
  obtain ⟨hAγ,hAη⟩ := lt_min_iff.mp hA'
  have hr : Room k A := Or.imp_right (hAη.trans ·) hη'
  have hg₂ := (hγ'.le.trans hb').trans (boundary_le hk)
  have hg₀ : 0 < γ := by linarith
  have hgk := below hk hg₀.le (hγ'.trans_le hb')
  obtain ⟨z,hz,hz',hh⟩ := choose_tolerance he
  have hread := read_layer hk hg hg₂ hgk (ha.trans_lt hA) hr hAγ hz
    (d:=cost k α b) (ε:=ε) (by
      unfold cost
      rw [mul_comm (-C) (k:ℝ),mul_neg,← neg_mul]
      exact (le_max_right _ _).trans_lt hC)
  exact on_layer hk ha hA hg₀ hg₂ hgk (cost_le _ ha hb₀.le) he hz hz' hh hread
    (ht _ hg hγ' _ hA) rate D hD

theorem exact_lower (hk : 2 ≤ k) (ha : 0 ≤ α) (hroom : 3 ≤ k ∨ α < Real.log 2)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Lower k M (fun _ => 0) (cost k α (boundary k)) :=
  from_layers hk ha hroom (boundary_gt hk) le_rfl (fun _ _ _ _ _ => tiny_zero _ _ _) rate

end
end Typical.Profile

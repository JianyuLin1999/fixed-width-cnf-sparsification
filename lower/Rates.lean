import Attained
import CoverRate
/-! A polynomial prefactor (including one depending on the chosen density)
cannot eliminate the logarithmic loss. Base two is used for the rate. -/
namespace Phase9.Rates
open Filter Phase3.CoverRate Phase3.StandardModel Phase9.Attained Phase9.MainBound Phase9.LocalBarrier
open scoped Classical

theorem price {u h : ℕ} (up : 0<u) (ε A : ℝ) (pos : 0<A) (p : ℕ)
    (L : ℕ → ℕ) (lo : ∀ᶠ t : ℕ in atTop, 1 ≤ (L t:ℝ)*((u:ℝ)⁻¹)^((t:ℝ)/24))
    (hi : ∀ᶠ t : ℕ in atTop, (L t:ℝ)≤A*((t:ℝ)^p*((2:ℝ)^(ε*(h:ℝ)))^t)) :
    Real.logb 2 (u:ℝ) ≤ 24*ε*h := by
  have U : (0:ℝ)<u := by exact_mod_cast up
  have exp : ∀ t : ℕ, ((u:ℝ)^(1/24:ℝ))^t * ((u:ℝ)⁻¹)^((t:ℝ)/24)=1 := by
    intro t
    rw [←Real.rpow_mul_natCast U.le,Real.inv_rpow U.le]
    have ex : (1/24:ℝ)*t=(t:ℝ)/24 := by ring
    rw [ex,mul_inv_cancel₀ (Real.rpow_pos_of_pos U _).ne']
  have rate : (u:ℝ)^(1/24:ℝ)≤(2:ℝ)^(ε*h) := by
    apply exponential_rate p (Real.rpow_pos_of_pos U _) (by positivity) pos
    filter_upwards [lo,hi] with t low high
    have q := (le_of_mul_le_mul_right (a:=((u:ℝ)⁻¹)^((t:ℝ)/24))
      (show ((u:ℝ)^(1/24:ℝ))^t*((u:ℝ)⁻¹)^((t:ℝ)/24) ≤ (L t:ℝ)*((u:ℝ)⁻¹)^((t:ℝ)/24) from
        (exp t).le.trans low) (by positivity))
    exact q.trans high
  have logs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (Real.rpow_pos_of_pos U _) rate
  rw [Real.logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)] at logs
  simp only [Real.logb,Real.log_rpow U] at logs ⊢
  calc
    Real.log (u:ℝ)/Real.log 2 = 24*((1/24)*Real.log (u:ℝ)/Real.log 2) := by ring
    _ ≤ 24*(ε*h) := mul_le_mul_of_nonneg_left logs (by norm_num)
    _ = _ := by ring

/-- A decomposition upper bound measured on every sufficiently large block count
must pay the displayed price on these inputs. The scalar A can absorb h^p. -/
theorem necessary {u : ℕ} (up : 0<u) (hard : Hard u) (ε A : ℝ) (pos : 0<A) (p : ℕ)
    (uniform : ∀ H : Finset (Finset (B u)), (∀ e∈H,e.card=3) →
      ∀ᶠ t : ℕ in atTop, ∃ (k : ℕ) (Gs : Fin k → Formula (Fin t × B u)),
      (∀ a, (Gs a).card≤t*u^16*density u) ∧ (∀ a,∀ c∈Gs a,c.card≤3) ∧
      (∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z) ∧
      (k:ℝ)≤A*((t:ℝ)^p*((2:ℝ)^(ε*((u^16:ℕ):ℝ)))^t)) :
    Real.logb 2 (u:ℝ)≤24*ε*((u^16:ℕ):ℝ) := by
  classical
  obtain ⟨R,H,_,_,tri,_,_,_,bound⟩ := hard
  let qualifies (t k : ℕ) := ∃ (Gs : Fin k → Formula (Fin t × B u)),
      (∀ a, (Gs a).card≤t*u^16*density u) ∧ (∀ a,∀ c∈Gs a,c.card≤3) ∧
      (∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z) ∧
      (k:ℝ)≤A*((t:ℝ)^p*((2:ℝ)^(ε*((u^16:ℕ):ℝ)))^t)
  let L (t : ℕ) := if h : ∃ k, qualifies t k then Classical.choose h else 0
  have ok : ∀ᶠ t : ℕ in atTop, qualifies t (L t) := by
    filter_upwards [uniform H tri] with t ht
    change ∃ k, qualifies t k at ht
    simpa [L,ht] using Classical.choose_spec ht
  apply price up ε A pos p L
  · filter_upwards [ok] with t ht
    obtain ⟨Gs,sz,wid,cov,_⟩ := ht
    exact bound t (L t) Gs sz wid cov
  · filter_upwards [ok] with t ht
    obtain ⟨_,_,_,_,price⟩ := ht
    exact price

/-- No constant cost in the exponent per block suffices at these densities,
even with an arbitrary density-dependent fixed polynomial prefactor. -/
theorem no_constant (K : ℝ) : ∀ᶠ u : ℕ in atTop,
    ¬∃ (A : ℝ) (p : ℕ), 0<A ∧
    ∀ H : Finset (Finset (B u)), (∀ e∈H,e.card=3) →
      ∀ᶠ t : ℕ in atTop, ∃ (k : ℕ) (Gs : Fin k → Formula (Fin t × B u)),
      (∀ a, (Gs a).card≤t*u^16*density u) ∧ (∀ a,∀ c∈Gs a,c.card≤3) ∧
      (∀ z,models (input t H) z ↔ ∃ a,models (Gs a) z) ∧
      (k:ℝ)≤A*((t:ℝ)^p*((2:ℝ)^K)^t) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2:ℝ)^(24*K))
  filter_upwards [eventually_hard,eventually_ge_atTop m,eventually_ge_atTop 1] with u hard big pos
  rintro ⟨A,p,ap,all⟩
  have Hpos : (((u^16:ℕ):ℝ))≠0 := by exact_mod_cast (pow_ne_zero _ (by omega : u≠0))
  let h : ℝ := ((u^16:ℕ):ℝ)
  have norm : K/h*h = K := div_mul_cancel₀ _ Hpos
  have low := necessary (show 0<u by omega) hard (K/h) A ap p (by
    intro H tri
    filter_upwards [all H tri] with t ht
    obtain ⟨k,G,sz,wi,co,nu⟩ := ht
    refine ⟨k,G,sz,wi,co,?_⟩
    change (k:ℝ)≤A*((t:ℝ)^p*((2:ℝ)^((K/h)*h))^t)
    rwa [norm])
  have e : 24*(K/h)*((u^16:ℕ):ℝ)=24*K := by change 24*(K/h)*h=24*K;rw [mul_assoc,norm]
  rw [e] at low
  have lt : (2:ℝ)^(24*K)<u := hm.trans_le (by exact_mod_cast big)
  exact not_lt_of_ge low ((Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (show 0<u by omega))).mpr lt)
end Phase9.Rates

import TunedContinuum

/-!
# What a shrinking width-dependent rate cutoff must satisfy
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

variable {ε C D : ℝ}


/-- Allows a rate cutoff that changes with width. Either resource bound
may be chosen separately for each member of the cover. -/
def Fits (k : ℕ) (ε C : ℝ) :=
  ∃ P : ℕ → ℝ, PolyBound P ∧
  ∀ᶠ n : ℕ in atTop, ∀ F : CNF n, positiveInput k F →
    ∃ (M : ℕ) (G : Fin M → CNF n), (∀ i, width k (G i)) ∧ covered G = sol F ∧
    (M:ℝ) ≤ P n * 2^(ε*n) ∧ ∀ i, Small k C ε (G i)

def Window (η : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ η k → Fits k ε C

theorem Hard.excludes (h : Hard k d ε D) (hk : 2 ≤ k) (hc : 0 ≤ C)
    (he : 0 < ε) (hd : (C/ε)^k ≤ D) : ¬Fits k ε C := by
  obtain ⟨H,hH,hl⟩ := h
  rintro ⟨P,hP,hp⟩
  obtain ⟨m,⟨μ,hμ,hr⟩,hu⟩ := ((hl P hP 1 zero_lt_one).and
    ((size_tendsto (by omega : 0 < k) d).eventually hp)).exists
  obtain ⟨M,G,hw,hc',hM,hs⟩ := hu _ (positive_copies hH m)
  obtain ⟨i,hi⟩ := hr.1 G hw hc'.le hM (by rw [hc',hμ.1])
  rcases hs i with h|h
  · exact hi.2.1.not_ge (h.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
  obtain ⟨v,hv⟩ := hi.2.2
  exact hv.not_ge ((h v).trans (hd.trans (le_mul_of_one_le_left
    ((by positivity : 0 ≤ (C/ε)^k).trans hd) (by exact_mod_cast (show 1 ≤ k by omega)))))

theorem Fits.obligation (hk : 2 ≤ k) (hc : 0 ≤ C) (he : 0 < ε) (he' : ε ≤ limit k)
    (f : Fits k ε C) : density k ε < (C/ε)^k := by
  obtain ⟨d,_,_,_,_,h⟩ := continuum hk he he'
  exact lt_of_not_ge fun hh => h.excludes hk hc he hh f

def inversePower (k : ℕ) (x : ℝ) := 1/x^k

theorem inverse_small (hk : 10041 ≤ k) {x : ℝ} (hx : k ≤ x) : inversePower k x ≤ limit k := by
  have hk' : 0 < k := by omega
  have h : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx k)
  have hh : (2:ℝ)^10020 ≤ (k:ℝ)^(k-21) :=
    (pow_le_pow_left₀ (by norm_num) h _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (k:ℝ)^21)).trans_eq
    (by rw [← pow_add,Nat.sub_add_cancel (by omega)])

theorem inverse_log (hk : 0 < k) {x : ℝ} (hx : k ≤ x) :
    (k:ℝ) * Real.log k ≤ logarithm (inversePower k x) := by
  have hk' : 0 < (k:ℝ) := by positivity
  have hx' : 0 < x := hk'.trans_le hx
  rw [logarithm,inversePower,one_div,div_inv_eq_mul,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  linarith only [Real.log_two_gt_d9,mul_le_mul_of_nonneg_left (Real.log_le_log hk' hx) hk'.le]

end
end Flagship.Tuned

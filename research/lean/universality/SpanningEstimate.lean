import SparseScales

/-!
# The finite error in passing from pre-embedding to universality
-/
namespace Flagship.Containers.Routing.Universality
open Finset Function Fragments Sprinkle Filter
open scoped Classical Topology
noncomputable section
variable {n i j k l m Δ : ℕ} {p q x y z u a b d t δ ρ α ε ω : ℝ}

theorem tail_error (hn : 0 < n) (hΔ : 1 ≤ Δ) (hp : 0 < p)
    (hd : (Δ:ℝ) ≤ ω) (hs : 32*scale n ≤ ω^2) (P : Host n → Prop) :
    (family n Δ P).card * Real.exp (-(p*(n/ω)/(4*(p/ω^6)))) ≤ Real.exp (-(n:ℝ)) := by
  have hω : 0 < ω := (show (0:ℝ) < Δ by positivity).trans_le hd
  have hj : 4 ≤ scale n := by unfold scale;omega
  have hc : ((family n Δ P).card:ℝ) ≤ (2:ℝ)^(2*scale n*(n*Δ)) := by
    exact_mod_cast family_count (scale_pairs n) (by omega) P Δ
  have hb : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by norm_num) hb _))
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast
  rw [show p*((n:ℝ)/ω)/(4*(p/ω^6)) = n*ω^5/4 by field_simp]
  linarith [mul_le_mul_of_nonneg_left (scale_exponent hΔ hj hd hs)
    (show (0:ℝ) ≤ n by positivity)]

def prepError (n Δ : ℕ) (ω p : ℝ) :=
  coin (pairs n) p
    (defect (family n Δ (fun H => Sufficient H ω p)) copies (p/ω^6) (n/ω))

def universalError (n Δ : ℕ) (ρ u : ℝ) :=
  coin (pairs n) u (fun G => mark (¬Universal G Δ ρ))

theorem finite_transfer (hn : 0 < n) (hΔ : 1 ≤ Δ) (hρ : 0 < ρ)
    (hd : (Δ:ℝ) ≤ factor α n) (hs : 32*scale n ≤ factor α n^2)
    (hu : 2*strength ρ α n ≤ u) (hu' : u ≤ 1) :
    universalError n Δ ρ u ≤ prepError n Δ (factor α n) (strength ρ α n) +
      Real.exp (-(n:ℝ)) := by
  have hω : 0 < factor α n := by unfold factor;positivity
  have hp : 0 < strength ρ α n := by unfold strength; positivity
  have hq : 0 < strength ρ α n / factor α n ^ 6 := by positivity
  rw [universalError,failure]
  refine (two_round (show 4 ≤ scale n by unfold scale;omega) (scale_pairs n)
    (fun _ hH _ hG => copy_edges hH hG) hq (scale_q hω hs hp.le) hu hu'
      (n/factor α n)).trans (add_le_add ?_ (tail_error hn hΔ hp hd hs _))
  exact coin_mono hp.le (by linarith) fun G _ =>
    defect_mono (fun H h => one_sufficient hn hρ h α) Δ _ _ G

end
end Flagship.Containers.Routing.Universality

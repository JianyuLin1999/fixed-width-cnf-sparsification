import SplitFiniteBound

/-!
# A linear cutoff for separated counterexamples
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

theorem OnGrid.round (g : OnGrid w k) (hk : 0 < k) (hu : mass w S < m+1) :
    mass w S ≤ m+1 - 1/(k:ℝ) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨n,hn⟩ := g.total S
  have ht : n < k*(m+1) := by
    exact_mod_cast (show (n:ℝ) < k*(m+1) by nlinarith)
  have hr : (n:ℝ)+1 ≤ k*(m+1) := by
    exact_mod_cast (show n+1 ≤ k*(m+1) from ht)
  rw [le_sub_iff_add_le,←le_sub_iff_add_le',div_le_iff₀ hp]
  linarith

/-- Rounding the weights improves the cutoff by two levels. -/
theorem tilted_level {K : ℝ} (hK : 5 ≤ K) (hKm : 2*K ≤ m+1)
    (ht : t ≤ m+1-1/K) :
    tilted ((2*K+1)/(2*K+2)) t ≤ m := by
  have hp : 0 < K := by linarith
  refine max_le (by linarith [show 0 < 1/K by positivity]) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hg := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*K+1 by positivity)
  have he : (2*K+1)*(1/K) = 2 + 1/K := by field_simp
  linarith [show 0 < 1/K by positivity]

theorem Family.separated_level (h : Family W w f T) (g : OnGrid w k)
    (hk : 0 < k) (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (hu : left W w f T J ≤ m+1-1/(k:ℝ))
    (hm : 2 * max k 5 ≤ m+1) : J.card ≤ 2^m := by
  let K : ℝ := ↑(max k 5)
  let b := (2*K+1)/(2*K+2)
  have hK : 5 ≤ K := by unfold K; exact_mod_cast (show 5 ≤ max k 5 from le_max_right _ _)
  have h₁ : (k:ℝ) ≤ K := by unfold K; exact_mod_cast (show k ≤ max k 5 from le_max_left _ _)
  have h₂ : 2*K ≤ m+1 := by unfold K; exact_mod_cast hm
  have hp : 0 < K := by linarith
  have hb : 11/12 ≤ b := by
    unfold b
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb' : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hx : (1-b)*(2*K+1) ≤ b := by
    apply le_of_eq
    unfold b
    field_simp
    ring
  have ht := hu.trans (sub_le_sub_left
    (one_div_le_one_div_of_le (by exact_mod_cast hk) h₁) _)
  have hh := (h.discount g hk h₁ (by linarith) hb hb' hx hs hf).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (tilted_level hK h₂ ht))
  rw [Real.rpow_natCast] at hh
  exact_mod_cast hh

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

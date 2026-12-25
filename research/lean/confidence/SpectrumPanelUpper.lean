import SpectrumSelect
import SpectrumRemainder
import SpectrumScale

/-!
# An upper bound uniform over a whole price interval
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

def prefactor (h k : ℕ) (a : ℝ) := k + k * exp (4*delay h) + 2^k * a^2

def expense (h k : ℕ) (a t δ : ℝ) :=
  4*(k:ℝ)^2*t*δ^2 + prefactor h k a * exp (-(t*(δ/2)))

theorem expense_nn (h k : ℕ) (a δ : ℝ) (ht : 0 ≤ t) : 0 ≤ expense h k a t δ := by
  unfold expense prefactor
  positivity

theorem fine_error (ht : 0 ≤ t) (hd : 0 < δ) (ha : m ≤ k) (h : ℕ) (a : ℝ) :
    k * exp (-(t*δ)) + m * exp (4*delay h+t*δ-t/fine δ) +
      2^k * a^2 * exp (-(t*(δ/2))) ≤ prefactor h k a * exp (-(t*(δ/2))) := by
  have hb : t/fine δ = 2*t*δ := by unfold fine; field_simp
  unfold prefactor
  rw [hb,add_mul,add_mul,mul_assoc (k:ℝ) (exp _),←exp_add]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul (by exact_mod_cast ha) (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
    (Nat.cast_nonneg _)

theorem panel_weighted (hw : ∀ v, 0 < w v) (hr : 1 ≤ r)
    (hH : ranked H W r) (hc : Costly H w T) (hT : 0 ≤ T) (hh : 12 ≤ h) (hr' : r ≤ 2^h)
    (hk : 1 ≤ k) (hd : 0 < δ) (hd' : δ ≤ 1/16) (hδ : (k:ℝ)*(4*δ^2)+δ ≤ 1)
    (hn : ¬ Pack H W w T δ (k+1)) (hu : 2*(T+δ) ≤ M)
    (hC : Controlled r M L a) (ha : 0 < a) (ht : 0 < t) (hl : 4*L ≤ t) :
    exp (t*T) * survive H W w t ≤ envelope r k T t + expense h k a t δ := by
  obtain ⟨A,hA,hs,hn',hm⟩ := cores hw hH hc (by linarith) hn
  obtain ⟨C,F,e,hf,hp⟩ := scale_list hw hH hh hr' ht.le (fine_big hd hd') hn'
  have h₁ := select_panel hw hr hH hc hT hd hd' hδ hk hA ht.le hs hf
  have h₂ := hC.rest hr ha hw hH hc hT hd hu ht hl hA hm
  unfold expense
  linarith only [hp,h₁,h₂,fine_error ht.le hd hA h a]

end
end Flagship.Containers.Routing.Precision.Spectrum

import SpectrumExtend
import SpectrumLimit

/-!
# Uniform control of the normalized probability on a bounded interval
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

open Filter Topology

def Controlled (r : ℕ) (M L a : ℝ) : Prop :=
  ∀ s ≥ L, exp (s*M) * worst r M s false ≤ a

theorem controlled (hr : 1 ≤ r) (hM : 0 ≤ M) :
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ Controlled r M L a := by
  have hh := (limit hr hM false).eventually
    (gt_mem_nhds (show (index r M:ℝ) < index r M+1 by linarith))
  obtain ⟨L,hL⟩ := eventually_atTop.1 hh
  exact ⟨max 1 L, index r M+1,lt_of_lt_of_le one_pos (le_max_left _ _),by positivity,
    fun s hs => (hL s ((le_max_right _ _).trans hs)).le⟩

omit [DecidableEq V] in
theorem Controlled.bound (h : Controlled r M L a) (hr : 1 ≤ r)
    (hw : ∀ v, 0 < w v) (hH : ranked H W r) (hc : Costly H w T)
    (hT : 0 ≤ T) (hu : T ≤ M) (ht : 0 < t) (hl : L ≤ t) :
    survive H W w t ≤ a * exp (-(t*T)) := by
  have he : survive H W w t ≤ worst r T t false := by
    rcases hT.eq_or_lt with hT|hT
    · subst T
      rw [zero_worst hr ht]
      refine le_trans ?_ (Profile.fixed W w t 1).le
      apply Profile.monotone ht.le (fun v _ => (hw v).le)
      intro X _
      unfold okay
      split <;> norm_num
    exact embed_all (fun v => (hw v).le) hH hc ht hT false
  rw [exp_neg,←div_eq_mul_inv,le_div_iff₀' (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
    ((normalized_mono hr hT ht hu false).trans (h t hl))

end
end Flagship.Containers.Routing.Precision.Spectrum

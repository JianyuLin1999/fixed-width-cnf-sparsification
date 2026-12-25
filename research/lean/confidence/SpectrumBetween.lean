import SpectrumBracket
import SpectrumEnvelope

/-!
# Limits between two successive scales of additional cost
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

theorem between {f : ℝ → ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M) (strict : Bool)
    (hf : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ M)
    (hh : ∀ᶠ t in atTop, (tolerances r (index r M) (f t) j).Nonempty ∧
      (tolerances r (index r M) (f t) (j+1)).Nonempty)
    (hl : Tendsto (fun t => t*deficit r (index r M) (f t) j) atTop (𝓝 0))
    (hu : Tendsto (fun t => t*deficit r (index r M) (f t) (j+1)) atTop atTop) :
    Tendsto (fun t => exp (t*f t) * worst r (f t) t strict) atTop (𝓝 (j:ℝ)) := by
  let k := index r M
  have hl' : Tendsto (fun t => (j:ℝ)*exp (-(t*deficit r k (f t) j)))
      atTop (𝓝 (j:ℝ)) := by
    simpa [k] using (hl.neg.rexp.const_mul (j:ℝ))
  have hu' : Tendsto (fun t => (j:ℝ)+((k:ℝ)-j)*exp (-(t*deficit r k (f t) (j+1))))
      atTop (𝓝 (j:ℝ)) := by
    simpa [Function.comp_def,k] using (tendsto_const_nhds (x:=(j:ℝ))).add
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul ((k:ℝ)-j))
  have he : Tendsto (fun t => envelope r k (f t) t) atTop (𝓝 (j:ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu' ?_ ?_
    · filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with t ht ht'
      exact deficit_lower ht' ht.1
    filter_upwards [hf,hh,eventually_ge_atTop (0:ℝ)] with t ht hd ht'
    exact deficit_upper hr ht.1 (index_pos hr hM) ht' hd.2
  simpa [k] using (moving_prices hr hM strict hf).add he

theorem top_scale {f : ℝ → ℝ} (hr : 1 ≤ r) (hM : 0 ≤ M) (strict : Bool)
    (hf : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ M)
    (hh : ∀ᶠ t in atTop, (tolerances r (index r M) (f t) (index r M)).Nonempty)
    (hl : Tendsto (fun t => t*deficit r (index r M) (f t) (index r M)) atTop (𝓝 0)) :
    Tendsto (fun t => exp (t*f t) * worst r (f t) t strict)
      atTop (𝓝 (index r M:ℝ)) := by
  let k := index r M
  have hl' : Tendsto (fun t => (k:ℝ)*exp (-(t*deficit r k (f t) k)))
      atTop (𝓝 (k:ℝ)) := by
    simpa [k] using (hl.neg.rexp.const_mul (k:ℝ))
  have he : Tendsto (fun t => envelope r k (f t) t) atTop (𝓝 (k:ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' tendsto_const_nhds ?_ ?_
    · filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with t ht ht'
      exact deficit_lower ht' ht
    filter_upwards [hf,eventually_ge_atTop (0:ℝ)] with t ht ht'
    obtain ⟨n,_,hn,u,hu,h⟩ := maximize hr ht.1 (index_pos hr hM) t
    exact h ▸ (hu.upper ht').trans (by exact_mod_cast hn : (n:ℝ) ≤ k)
  simpa [k] using (moving_prices hr hM strict hf).add he

end
end Flagship.Containers.Routing.Precision.Spectrum

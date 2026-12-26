import HeavyNestSpectrum
import HeavyLimit

/-!
# Critical-window transfer for a varying number of light sites
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
open scoped FinsetFamily
open Spectrum
variable {H G : Graph ℕ} {W S E Y A B C D : Finset ℕ} {w u : ℕ → ℝ}
variable {t T x : ℝ} {k r : ℕ}
variable {m d : ℕ}

open Filter Topology

theorem light_gap (ht : 0 < t) (hT : 0 < T) (hu : T ≤ 1) (hd : 1 ≤ d)
    (k : ℕ) (strict : Bool) :
    0 ≤ sSup (lightValues (k+d) d t T) - miss t (k+d) ∧
    sSup (lightValues (k+d) d t T) - miss t (k+d) ≤ worst d T t strict := by
  have h₀ : miss t d ≤ worst d T t strict := by
    obtain ⟨_,_,hr,_,ha,hf⟩ := attain hd 1
    rw [Nat.cast_one] at ha
    have h₂ := embed_all (fun _ => zero_le_one) hr
      (show Costly _ _ T from fun G hg => hu.trans (ha G hg)) ht hT strict
    rwa [hf,pow_one] at h₂
  have hl := light_spectrum ht hT hu hd k strict
  rw [hl.csSup_eq hl.nonempty,←blend_add]
  have hp := sub_nonneg.mpr h₀
  constructor
  · exact sub_nonneg.mpr (blend_mono ht.le k h₀)
  unfold blend
  rw [add_sub_add_left_eq_sub,←mul_sub]
  exact (mul_le_of_le_one_left hp (sub_le_self _ (miss_nonneg ht.le k))).trans
    (sub_le_self _ (miss_nonneg ht.le d))

theorem light_transfer (c : ℝ) (D : ℕ → ℕ) (P : ℕ → ℝ)
    (hD : ∀ᶠ r in atTop, 1 ≤ D r ∧ D r ≤ r)
    (hP : ∀ᶠ r in atTop, 0 < P r ∧ P r ≤ 1)
    (strict : Bool)
    (h : Tendsto (fun r : ℕ => worst (D r) (P r) (log r+c) strict) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ => sSup (lightValues r (D r) (log r+c) (P r))) atTop
      (𝓝 (1-exp (-exp (-c)))) := by
  have ht : Tendsto (fun r : ℕ => log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ r : ℕ in atTop,
      miss (log r+c) r ≤ sSup (lightValues r (D r) (log r+c) (P r)) ∧
      sSup (lightValues r (D r) (log r+c) (P r)) ≤
        miss (log r+c) r + worst (D r) (P r) (log r+c) strict := by
    filter_upwards [hD,hP,ht.eventually (eventually_gt_atTop (-c))] with r hd hp ht'
    have hg := light_gap (show 0 < log r+c by linarith) hp.1 hp.2 hd.1 (r-D r) strict
    rw [Nat.sub_add_cancel hd.2] at hg
    exact ⟨sub_nonneg.mp hg.1,sub_le_iff_le_add'.mp hg.2⟩
  have ha := (critical_miss c).add h
  rw [add_zero] at ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (critical_miss c) ha
    (hb.mono fun _ he => he.1) (hb.mono fun _ he => he.2)

end
end Flagship.Containers.Routing.Precision.Heavy

import HitMoments

/-!
# Simultaneous availability on every covered suffix of the process
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

theorem deficit_limit (hΔ : 2 ≤ Δ) (hi : HKMP Δ) (ha : 0 < a) (ha' : a < 1) (x : ℝ) :
    Tendsto (fun n => deficitRate n Δ (oneSize n (Δ+1) a) (window n Δ x)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    filter_upwards [window_bounds hΔ x] with n hw
    exact hz.trans_le (deficit_pos hw.1 hw.2.2.1 _ _ _)
  intro z hz
  have hd : 0 < Δ+1 := by omega
  have hl : Tendsto (fun y : ℝ => 16 * (0 + Real.exp (-y)) +
        16 * ↑(Δ+1:ℕ) * 0 * Real.exp (-x) - 16 * Real.exp (-x)) (𝓝[<] x) (𝓝 0) := by
    simpa only [ContinuousWithinAt,zero_add,mul_zero,zero_mul,add_zero,sub_self] using
      (show Continuous (fun y : ℝ => 16 * (0 + Real.exp (-y)) +
        16 * ↑(Δ+1:ℕ) * 0 * Real.exp (-x) - 16 * Real.exp (-x)) by fun_prop).continuousWithinAt
        (x:=x) (s:=Set.Iio x)
  obtain ⟨y,hxy,hy⟩ := (Eventually.and (show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin)
    (hl.eventually_lt_const hz)).exists
  have hx := avgZ_limit hΔ x
  have h₁ := ordinary_zero hi ha ha'
  have h₂ := (avgZ_limit hΔ y).comp (leftover ha ha' hd)
  have h₃ := fraction ha ha' hd
  have hs := ((((h₁.add h₂).const_mul 16).add ((h₃.const_mul
    (16 * ↑(Δ+1:ℕ):ℝ)).mul hx)).sub (hx.const_mul 16)).eventually_lt_const hy
  filter_upwards [hs,window_removed hΔ ha ha' hxy,window_bounds hΔ x,
    (leftover ha ha' hd).eventually (window_bounds hΔ y),chunk_residue ha hd ha',
    eventually_gt_atTop (0:ℕ)] with n hs hn hw hy' hc h0
  obtain ⟨t,ht⟩ := hc.2
  have h := trial_bound h0 (show oneSize n (Δ+1) a ≤ n by omega) hw.1 hw.2.2.1 Δ
  have h' := avgZ_anti hy'.1 hn hw.2.2.1 (n-oneSize n (Δ+1) a) Δ
  simp only [Function.comp_apply] at hs
  linarith only [h,h',hs]

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot

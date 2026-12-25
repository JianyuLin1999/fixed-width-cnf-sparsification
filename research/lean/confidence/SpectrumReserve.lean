import SpectrumCharge
import SpectrumMass

/-!
# A scale-dependent penalty for every nonsingleton residual test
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

structure Reserve (H : Graph V) (W : Finset V) (w : V → ℝ)
    (T b : ℝ) (B D : Finset V) (G : Graph V) (a : ℝ) : Prop where
  sub : B ⊆ D
  base : D ⊆ W
  hits : Hits G (outside H D)
  total : T + a = mass w D + b * Fragments.price w G

theorem Reserve.paid (h : Reserve H W w T b B D G a)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) :
    (b-1) * Fragments.price w G ≤ a := by
  have h₁ := outside_budget hw hc D G h.hits
  change T - mass w D ≤ _ at h₁
  linarith only [h.total,h₁]

theorem Reserve.nonneg (h : Reserve H W w T b B D G a)
    (hw : ∀ v, 0 < w v) (hc : Costly H w T) (hb : 1 ≤ b) : 0 ≤ a :=
  (mul_nonneg (sub_nonneg.mpr hb) (nn hw G)).trans (h.paid hw hc)

theorem Reserve.limit (h : Reserve H W w T b B D G a)
    (hw : ∀ v, 0 < w v) (hb : 1 ≤ b) : mass w D ≤ T+a := by
  rw [h.total]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (nn hw _))

theorem reserve (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hB : B ⊆ W)
    (T : ℝ) (hb : 1 ≤ b) :
    ∃ D G a, Reserve H W w T b B D G a ∧
      Costly (outside H B) (fun v => b * w v) (b * (T+a-mass w B)) := by
  have h₀ := (outside_rank hr B).base
  have hb' : 0 < b := by linarith
  obtain ⟨A,ha,hc⟩ := optimum h₀ (fun v => mul_pos hb' (hw v))
  let S := sites A (W \ B)
  let D := B ∪ S
  let G := A \ singles S
  let a := mass w D + b * Fragments.price w G - T
  have hS : S ⊆ W \ B := sites_in _ _
  have hm : mass w D = mass w B + mass w S := mass_add (disjoint_left.mpr
    (fun _ hv hs => (mem_sdiff.mp (hS hs)).2 hv)) w
  have hh : Hits G (outside H D) := by
    have h := rest ha S
    refine ⟨?_,h.2⟩
    intro E he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    exact h.1 _ (mem_filter.mpr ⟨mem_filter.mpr ⟨he,he'.mono_right subset_union_left⟩,
      he'.mono_right subset_union_right⟩)
  refine ⟨D,G,a,⟨subset_union_left,union_subset hB (hS.trans sdiff_subset),hh,
    by unfold a; ring⟩,?_⟩
  intro J hj
  have hg : b^2 * Fragments.price w G ≤ Fragments.price (fun v => b*w v) G :=
    gain hw hb (fun _ hf => large_size h₀ ha hf)
  have h₁ := cost_rest (sites_sub A (W \ B)) (fun v => b * w v)
  rw [←mul_sum] at h₁
  change Fragments.price (fun v => b*w v) G + b * mass w S = _ at h₁
  unfold a
  rw [hm]
  linarith only [hg,h₁,hc _ hj]

end
end Flagship.Containers.Routing.Precision.Spectrum

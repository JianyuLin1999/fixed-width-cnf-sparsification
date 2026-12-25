import SpectrumPrefix

/-!
# Selecting singletons with expensive exclusive links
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

theorem restricted (hb : Based H W) (hg : Covers G H) (w : V → ℝ) (S : Finset V) :
    ∃ A, Best H S w (1/2) A := by
  let f := adjusted S w (1/2)
  let candidates := W.powerset.powerset.filter (fun A => Covers A H)
  have hmem (A) (ha : Covers A H) : A ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,ha⟩
    intro F hf
    obtain ⟨E,he,hfe⟩ := (ha.2 _ hf).2
    exact mem_powerset.mpr (hfe.trans (hb E he).2)
  obtain ⟨A,ha,ho⟩ := exists_min_image candidates f ⟨G,hmem G hg⟩
  exact ⟨A,(mem_filter.mp ha).2,fun D hd => ho D (hmem D hd)⟩

theorem seed (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) (hx : Good H w T δ X) :
    ∃ B, Seed H W w T δ X B := by
  obtain ⟨G,hg,hd,hg'⟩ := cheap hw hr hx
  let S := sites G W
  have hs : sites G S = S := by
    refine Subset.antisymm (sites_in _ _) fun v hv => ?_
    exact mem_filter.mpr ⟨hv,(mem_filter.mp hv).2⟩
  obtain ⟨A,ha⟩ := restricted hr.base hg w S
  let B := sites A S
  have h₁ := ha.2 G hg
  have h₂ := discount hw hr.base hg hg'
  unfold adjusted at h₁ h₂
  rw [hs] at h₁
  change Fragments.price w A - 1 / 2 * (∑ v ∈ B, w v) ≤
    Fragments.price w G - 1 / 2 * (∑ v ∈ S, w v) at h₁
  change 2 * (Fragments.price w G - 1 / 2 * (∑ v ∈ S, w v)) ≤ T + δ at h₂
  have hl : T - δ ≤ ∑ v ∈ B, w v := by linarith [hc _ (to_hits ha.1)]
  have hu : Fragments.price w G ≤ T + δ := by
    have h₃ : (∑ v ∈ S, w v) ≤ Fragments.price w G := by
      have hs' : singles S ⊆ G := sites_sub G W
      linarith [cost_rest hs' w,nn hw (G \ singles S)]
    linarith
  have hb : B ⊆ S := sites_in A S
  have hh : singles B ⊆ G := by
    intro F hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact (mem_filter.mp (hb hv)).2
  exact ⟨B,near_of hw hg hh (hb.trans (sites_in _ _)) hl hu,
    fun _ hv => by
      simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using link_price hw ha (by norm_num) hv,
    G,hg,hh,hd,hu⟩

end
end Flagship.Containers.Routing.Precision.Spectrum

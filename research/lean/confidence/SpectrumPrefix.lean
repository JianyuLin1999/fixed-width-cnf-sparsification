import SpectrumNear

/-!
# Cheap covers after fixing a prefix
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

def Good (H : Graph V) (w : V → ℝ) (T δ : ℝ) (X : Finset V) : Prop :=
  Legal H X ∧ ¬ Costly (live H X) (fun v => 2 * w v) (2 * (T + δ))

def Seed (H : Graph V) (W : Finset V) (w : V → ℝ) (T δ : ℝ)
    (X B : Finset V) : Prop :=
  Near H W w T δ B ∧
  (∀ v ∈ B, Costly (branch H B v) w (1/2)) ∧
  ∃ G, Covers G H ∧ singles B ⊆ G ∧ (∀ F ∈ G, Disjoint F X) ∧
    Fragments.price w G ≤ T + δ

theorem cheap (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hx : Good H w T δ X) :
    ∃ G, Covers G H ∧ (∀ F ∈ G, Disjoint F X) ∧
        Fragments.price (fun v => 2 * w v) G ≤ 2 * (T + δ) := by
  obtain ⟨G,hg,ho⟩ := optimum (live_rank hr X).base (fun v => mul_pos (by norm_num : (0:ℝ) < 2) (hw v))
  have hh := residual_cover hx.1
  refine ⟨G,⟨?_,?_⟩,?_,?_⟩
  · intro E he
    obtain ⟨F,hf,hs⟩ := hh.1 E he
    obtain ⟨D,hd,hd'⟩ := hg.1 F hf
    exact ⟨D,hd,hd'.trans hs⟩
  · intro F hf
    obtain ⟨hn,D,hd,hs⟩ := hg.2 F hf
    obtain ⟨E,he,hde⟩ := (hh.2 _ hd).2
    exact ⟨hn,E,he,hs.trans hde⟩
  · intro F hf
    obtain ⟨D,hd,hs⟩ := (hg.2 F hf).2
    obtain ⟨E,_,rfl⟩ := (lives hd).1
    exact disjoint_left.mpr fun _ hf' => (mem_sdiff.mp (hs hf')).2
  exact le_of_not_gt fun h => hx.2 (fun A ha => h.le.trans (ho A ha))

theorem discount (hw : ∀ v, 0 < w v) (hb : Based H W) (hg : Covers G H)
    (hd : Fragments.price (fun v => 2 * w v) G ≤ 2 * (T + δ)) :
    2 * adjusted W w (1/2) G ≤ T + δ := by
  have h₁ := gain hw (by norm_num : (1:ℝ) ≤ 2)
    (fun _ hf => large_size hb hg hf)
  have h₂ := cost_rest (sites_sub G W) (fun v => 2 * w v)
  rw [← mul_sum] at h₂
  unfold adjusted
  linarith [cost_rest (sites_sub G W) w]

end
end Flagship.Containers.Routing.Precision.Spectrum

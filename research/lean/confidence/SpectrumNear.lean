import PeakLinks

/-!
# Almost optimal covers with a prescribed set of singletons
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

def Near (H : Graph V) (W : Finset V) (w : V → ℝ) (T δ : ℝ) (B : Finset V) : Prop :=
  B ⊆ W ∧ T - δ ≤ ∑ v ∈ B, w v ∧ (∑ v ∈ B, w v) ≤ T + δ ∧
    ∃ G, Hits G (outside H B) ∧ Fragments.price w G ≤ 2 * δ

def Pack (H : Graph V) (W : Finset V) (w : V → ℝ) (T δ : ℝ) (n : ℕ) : Prop :=
  ∃ f : Fin n → Finset V, (∀ i, Near H W w T δ (f i)) ∧
    ∀ i j, i ≠ j → (1:ℝ)/4 ≤ ∑ v ∈ f i \ f j, w v

theorem rest (hg : Covers G H) (B : Finset V) :
    Hits (G \ singles B) (outside H B) := by
  refine ⟨?_,fun F hf => (hg.2 F (mem_sdiff.mp hf).1).1⟩
  intro E he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  obtain ⟨F,hf,hs'⟩ := hg.1 E h
  refine ⟨F,mem_sdiff.mpr ⟨hf,?_⟩,hs'⟩
  intro ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact disjoint_left.mp h' (hs' (mem_singleton_self _)) hv

theorem cost_rest (hs : singles B ⊆ G) (w : V → ℝ) :
    Fragments.price w (G \ singles B) + (∑ v ∈ B, w v) = Fragments.price w G := by
  rw [←sites_price]
  exact sum_sdiff hs

theorem near_of (hw : ∀ v, 0 < w v) (hg : Covers G H)
    (hs : singles B ⊆ G) (hb : B ⊆ W)
    (hl : T - δ ≤ ∑ v ∈ B, w v) (hu : Fragments.price w G ≤ T + δ) :
    Near H W w T δ B := by
  have h := cost_rest hs w
  refine ⟨hb,hl,by linarith [nn hw (G \ singles B)],G \ singles B,rest hg B,?_⟩
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum

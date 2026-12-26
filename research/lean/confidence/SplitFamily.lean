import SpectrumGraph

/-!
# A unit condition on a family of weighted sets
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}

def omissions (f : I → Finset V) (J : Finset I) (v : V) := J.filter fun i => v ∉ f i

@[simp] theorem mem_omissions :
    i ∈ omissions f J v₀ ↔ i ∈ J ∧ v₀ ∉ f i := by simp [omissions]

def core (W : Finset V) (f : I → Finset V) (J : Finset I) :=
  W.filter fun v => ∀ i ∈ J, v ∈ f i

@[simp] theorem mem_core :
    v₀ ∈ core W f J ↔ v₀ ∈ W ∧ ∀ i ∈ J, v₀ ∈ f i := by simp [core]

theorem core_in (hi : i ∈ P) : core W f P ⊆ f i :=
  fun _ hu => (mem_core.mp hu).2 i hi

theorem core_anti (hp : P ⊆ J) : core W f J ⊆ core W f P := by
  intro v hv
  obtain ⟨h,hd⟩ := mem_core.mp hv
  exact mem_core.mpr ⟨h,fun i hi => hd i (hp hi)⟩

structure Family (W : Finset V) (w : V → ℝ) (f : I → Finset V) (T : ℝ) : Prop where
  pos : ∀ v, 0 ≤ w v
  inj : Injective f
  weight : ∀ i, mass w (f i) ≤ T
  unit : ∀ (J : Finset I) i, i ∈ J → ∀ v ∈ f i, (omissions f J v).Nonempty →
    1 ≤ mass w (core W f (omissions f J v) \ f i)

theorem of_optima (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i)) : Family W w f T := by
  refine ⟨fun v => (hw v).le,hi,fun i => (ho i).2.1.le,?_⟩
  rintro J i hi v hv ⟨j,hj⟩
  refine graph_link hw hr hc (ho i) hv (ho j) (mem_omissions.mp hj).2 ?_
  intro u hu hx hz
  exact mem_sdiff.mpr ⟨mem_core.mpr ⟨hu,fun k hk =>
    hz _ (ho k) (mem_omissions.mp hk).2⟩,hx⟩

theorem Family.mono (h : Family W w f T) (hu : U ⊆ S) : mass w U ≤ mass w S :=
  sum_le_sum_of_subset_of_nonneg hu fun v _ _ => h.pos v

theorem Family.price (h : Family W w f T) (hp : P.Nonempty) : mass w (core W f P) ≤ T := by
  obtain ⟨i,hi⟩ := hp
  exact (h.mono (core_in hi)).trans (h.weight _)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

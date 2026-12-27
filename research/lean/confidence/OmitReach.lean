import OmitStrict

/-!
# Independent sets force at least their mass into any external neighborhood
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

theorem Failure.reach (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (ha : A ⊆ living W f J)
    (hl : ∀ u ∈ A, ∀ v ∈ A, ({u,v} : Finset V) ∉ H)
    (hb : ∀ v ∈ living W f J, ∀ u ∈ A, ({v,u} : Finset V) ∈ H → v ∈ B) :
    mass w A ≤ mass w B := by
  rcases A.eq_empty_or_nonempty with he|he
  · rw [he,mass,sum_empty]
    exact sum_nonneg fun v _ => (hw v).le
  have h := a.expand hw hr hc ho ha he
  rw [links_vanish w hl,zero_add] at h
  let D := living W f J \ A
  have hg (u : V) (hu : u ∈ D) (hn : u ∉ B) : deg H A w u = 0 := by
    have hx : adj H A u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv,hg⟩ := adj_mem.mp hv
      exact hn (hb _ (mem_sdiff.mp hu).1 _ hv hg)
    rw [deg,hx,sum_empty]
  refine h.le.trans (le_trans ?_ (a.fam.mono (inter_subset_right : D ∩ B ⊆ B)))
  have ht : D ∩ B = D.filter fun v => v ∈ B := by ext; simp
  rw [mass,ht,sum_filter]
  refine sum_le_sum fun v hv => ?_
  by_cases hh : v ∈ B
  · rw [if_pos hh]
    exact mul_le_of_le_one_right (hw v).le (min_le_left _ _)
  rw [if_neg hh,hg _ hv hh,min_eq_right zero_le_one,mul_zero]

theorem trace_constant (ha : living W f P ⊆ f i) (hv : v₀ ∈ W)
    (hn : v₀ ∉ f i) (he : v₀ ∉ core W f P) (hj : j ∈ P) :
    v₀ ∉ f j := by
  have hh : ¬ ∀ k ∈ P, v₀ ∈ f k := fun h => he (mem_core.mpr ⟨hv,h⟩)
  push Not at hh
  obtain ⟨k,hk,hu⟩ := hh
  intro ht
  exact hn (ha (mem_filter.mpr ⟨hv,⟨filter_subset _ _,
    fun h => (mem_omissions.mp (h hj)).2 ht⟩,⟨k,mem_omissions.mpr ⟨hk,hu⟩⟩,v₀,rfl⟩))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

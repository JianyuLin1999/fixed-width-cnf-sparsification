import SpectrumPure
import SpectrumSeparate

/-!
# A unit of mass is needed to distinguish two optimal covers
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

theorem displace (hb : Pure H W w T B) (hd : Pure H W w T D)
    (hc : Costly H w T) (hw : ∀ v, 0 < w v) (hv : v₀ ∈ B) (hv' : v₀ ∉ D) :
    1 ≤ ∑ v ∈ D \ B, w v := by
  have hh : Hits (singles (D \ B)) (branch H B v₀) := by
    refine touches.mpr ?_
    intro F hf
    obtain ⟨E,he,rfl⟩ := mem_image.mp hf
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨u,hu,hu'⟩ := touches.mp hd.2.2 E he
    have hn : u ≠ v₀ := fun eq => hv' (eq ▸ hu')
    refine ⟨u,mem_erase.mpr ⟨hn,hu⟩,mem_sdiff.mpr ⟨hu',?_⟩⟩
    intro h
    exact hn (mem_singleton.mp (he' ▸ (mem_inter.mpr ⟨hu,h⟩ : u ∈ E ∩ B)))
  simpa only [sites_price] using hb.link hc hw hv _ hh

theorem Pure.distance (hb : Pure H W w T B) (hd : Pure H W w T D)
    (hc : Costly H w T) (hw : ∀ v, 0 < w v) (hne : B ≠ D) :
    1 ≤ ∑ v ∈ B \ D, w v := by
  by_cases h : D ⊆ B
  · have h' : ¬ B ⊆ D := fun ha => hne (Subset.antisymm ha h)
    obtain ⟨v,hv,hv'⟩ := not_subset.mp h'
    have h₁ := displace hb hd hc hw hv hv'
    rw [sdiff_eq_empty_iff_subset.mpr h,sum_empty] at h₁
    norm_num at h₁
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  exact displace hd hb hc hw hv hv'

theorem Pure.near (hb : Pure H W w T B) : Near H W w T 0 B := by
  refine ⟨hb.1,by simp [hb.2.1],by simp [hb.2.1],∅,?_,by simp [Fragments.price]⟩
  constructor
  · intro E he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    obtain ⟨v,hv,hv'⟩ := touches.mp hb.2.2 _ h
    exact (disjoint_left.mp h' hv hv').elim
  simp

theorem of_family (hw : ∀ v, 0 < w v) (hr : ranked H W r) (hc : Costly H w T)
    {f : Fin (n+1) → Finset V} (hi : Injective f)
    (hp : ∀ i, Pure H W w T (f i)) : Feasible r T (n+1) := by
  have hT : 0 ≤ T := (hp 0).2.1 ▸ (show 0 ≤ ∑ v ∈ f 0, w v from
    sum_nonneg (fun v _ => (hw v).le))
  have hs : Pack H W w T 0 (n+1) :=
    ⟨f,fun i => (hp i).near,fun i j hij => le_trans (by norm_num : (1:ℝ)/4 ≤ 1)
      ((hp i).distance (hp j) hc hw (hi.ne hij))⟩
  obtain ⟨u,hu,hf,hd,hc'⟩ := approximate hw hr hc hT zero_le_one hs
  exact ⟨u,fun v => (hu v).1,fun i => le_antisymm (by simpa using (hf i).2)
    (by simpa using (hf i).1),hd,by simpa using hc'⟩

end
end Flagship.Containers.Routing.Precision.Spectrum

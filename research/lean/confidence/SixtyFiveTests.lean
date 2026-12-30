import SixtyFiveSpectrum
import SixTests
import SpectrumLimit

/-!
# Attainable multiplicities and the graph probability limit
-/

namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real Filter Topology
open scoped Classical
noncomputable section
universe u
variable {T : ℝ}

/-- Exactly which positive multiplicities occur as subfamilies of optima. -/
theorem graph_multiplicity_twenty_thirds {n : ℕ} (hn : 0 < n) (hT : 0 ≤ T) (ht : T ≤ 20/3) :
    n ≤ 2 ^ ⌊T⌋₊ ↔
      ∃ (V : Type) (W : Finset V) (H : Finset (Finset V)) (w : V → ℝ)
        (f : Fin n → Finset V),
        (∀ E ∈ H, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ 2) ∧
        (∀ v, 0 < w v) ∧
        (∀ U ⊆ W, T ≤ (∑ v ∈ U, w v) + ∑ E ∈ H with E ⊆ W \ U, ∏ v ∈ E, w v) ∧
        Injective f ∧
        (∀ i, f i ⊆ W ∧ (∑ v ∈ f i, w v) = T ∧ ∀ E ∈ H, ∃ v ∈ E, v ∈ f i) := by
  rw [← graph_floor_twenty_thirds hT ht]
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system ((criterion (by decide) hT).mp h)
    have htest := (@direct_test_iff _ (Classical.typeDecidableEq _) _ _ _ _ hr hw).mp hc
    refine ⟨_,W,H,w,f,hr,hw,htest,hi,fun i => ?_⟩
    exact ⟨(ho i).1,(ho i).2.1,touches.mp (ho i).2.2⟩
  rintro ⟨V,W,H,w,f,hr,hw,hc,hi,ho⟩
  apply contains hw hr ((direct_test_iff hr hw).mpr hc) hi
  exact fun i => ⟨(ho i).1,(ho i).2.1,touches.mpr (ho i).2.2⟩

/-- The ordinary-sampling limit for both conventions on the price threshold. -/
theorem graph_limit_twenty_thirds (hT : 0 ≤ T) (ht : T ≤ 20/3) (strict : Bool) :
    Tendsto (fun t => exp (t*T) * worst 2 T t strict) atTop (𝓝 ((2:ℝ)^⌊T⌋₊)) := by
  simpa only [graph_floor_twenty_thirds hT ht,Nat.cast_pow,Nat.cast_ofNat] using
    (limit (r:=2) (by decide) hT strict)

end
end Flagship.Containers.Routing.Precision.Spectrum

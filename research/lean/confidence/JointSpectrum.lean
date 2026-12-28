import OmitSpectrum
import JointDeficit

/-!
# Integer spectra from joint trace bounds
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

theorem joint_count (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (he : ∀ P ⊆ J, P.Nonempty → ∃ i ∈ P,
      orderedTests (living W f P \ f i) P f (adj H (living W f P ∩ f i)) ∨
      ∀ Q ∈ traceParts W f P i, ∃ j ∈ Q, exchangeFree H w (f i) (f j)) :
    J.card ≤ 2^⌊T⌋₊ := by
  have hx : left W w f T J ≤ T := sub_le_self _ (sum_nonneg fun v _ => (hw v).le)
  refine le_trans (joint_induct hw hr hc hi ho ?_)
    (Nat.pow_le_pow_right (by decide) (Nat.floor_mono hx))
  intro P hp hn
  obtain ⟨i,hi',h⟩ := he P hp hn
  refine ⟨i,hi',?_⟩
  rcases h with h|h
  · exact joint_sorted hw hr hc ho hi' h
  exact joint_exchange hw hr hc ho hi' h

theorem exchange_spectrum (hw : ∀ v, 0 < w v) (hr : ranked H W 2)
    (hc : Costly H w T)
    (hd : ∀ A B, Pure H W w T A → Pure H W w T B → exchangeFree H w A B) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho (i : ↥J) : Pure H W w T i.val := mem_optimumCovers.mp i.property
  suffices h : (univ : Finset ↥J).card ≤ 2^⌊T⌋₊ by simpa [J] using h
  refine joint_count hw hr hc Subtype.val_injective ho fun P _ hn => ?_
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,hi,Or.inr fun Q hq => ?_⟩
  obtain ⟨j,hj⟩ := (traceParts_info hq).1
  exact ⟨j,hj,hd _ _ (ho i) (ho j)⟩

theorem LightPathFree.spectrum (h : LightPathFree H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ :=
  exchange_spectrum hw hr hc fun _ _ ha hb => h.exchange ha.1 hb.1

theorem P5Free.spectrum (h : P5Free H W)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ :=
  (h.light w).spectrum hw hr hc

theorem sortedNeighbors.spectrum (h : sortedNeighbors H W w)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T) :
    (optimumCovers H W w T).card ≤ 2^⌊T⌋₊ := by
  let J := optimumCovers H W w T
  have ho (i : ↥J) : Pure H W w T i.val := mem_optimumCovers.mp i.property
  suffices hh : (univ : Finset ↥J).card ≤ 2^⌊T⌋₊ by simpa [J] using hh
  refine joint_count hw hr hc Subtype.val_injective ho fun P _ hn => ?_
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,hi,Or.inl (h.ordered hw hr hc ho)⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import CoreInterval

/-!
# A joint minimizer over intensities and inner downsets
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

def pool (H : Graph V) (W : Finset V) :=
  W.powerset.powerset.filter fun K => Based K W ∧ Refines W K H

omit [DecidableEq V] in
theorem mem_pool : K ∈ pool H W ↔ Based K W ∧ Refines W K H := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · exact fun h => mem_filter.mpr ⟨mem_powerset.mpr
      (fun E he => mem_powerset.mpr (h.1 E he).2),h⟩

omit [DecidableEq V] in
theorem self_pool (hh : Based H W) : H ∈ pool H W :=
  mem_pool.mpr ⟨hh,fun _ _ h => h⟩

theorem minimise (hp : 0 < p) (hh : Based H W) (c : ℝ) :
    ∃ K ∈ pool H W, ∃ t ∈ Set.Icc (p/2) p, ∀ A ∈ pool H W,
      ∀ s ∈ Set.Icc (p/2) p, price K W p t - c*t ≤ price A W p s - c*s := by
  let I := Set.Icc (p/2) p
  have hi : I.Nonempty := ⟨p,by constructor <;> linarith⟩
  have hc (K : Graph V) (hk : K ∈ pool H W) :
      ∃ t ∈ I, IsMinOn (fun s => price K W p s - c*s) I t := by
    refine isCompact_Icc.exists_isMinOn hi ?_
    intro x hx
    have hs : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    exact (rate (mem_pool.mp hk).1 hs p c).continuousAt.continuousWithinAt
  choose! f hf hm using hc
  obtain ⟨K,hk,h₁⟩ := exists_min_image (pool H W)
    (fun A => price A W p (f A) - c*f A) ⟨_,self_pool hh⟩
  exact ⟨K,hk,f K,hf K hk,fun A ha _ hs => (h₁ A ha).trans (hm A ha hs)⟩

theorem refiner (hk : K ∈ pool H W)
    (hm : ∀ A ∈ pool H W, price K W p t ≤ price A W p t)
    (ht : p/2 < t) (ht' : t ≤ p) : Interior K W p t := by
  obtain ⟨hb,hr⟩ := mem_pool.mp hk
  refine ⟨hb,ht,ht',?_⟩
  intro A ha he
  have hl : Legal (residual A ∅ W) ∅ :=
    (residual_legal (empty_subset W)).mpr (by simpa)
  have hn : Based (residual A ∅ W) W := by
    intro E hE
    exact ⟨nonempty_iff_ne_empty.mpr fun h => hl E hE (by rw [h]),
      mem_powerset.mp (mem_powerset.mp (mem_filter.mp (self_mem A W ∅)).1 hE)⟩
  have h₁ : Refines W (residual A ∅ W) H := by
    intro Y hy hY
    exact hr _ hy (he _ hy (by simpa using (residual_legal hy).mp hY))
  have h₂ := hm _ (mem_pool.mpr ⟨hn,h₁⟩)
  rwa [price_clean] at h₂

end
end Flagship.Containers.Routing.Regular

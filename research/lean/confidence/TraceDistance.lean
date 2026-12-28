import TraceShore
import TracePacking
import TraceFilter

/-!
# Minimum distance after projection onto any vertex cover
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

theorem Failure.projection_two (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (h : avoidsEdges H (living W f J \ S))
    (hi : i ∈ J) (hj : j ∈ J) (hn : ¬ f i \ f j ⊆ S) :
    2 ≤ ((f j \ f i) ∩ S).card := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  have hs := trace_sub ho hj hi
  have ht := a.trace_two hw hr hc ho ((adj_sub H _ _).trans hs)
    (trace_shore hw hr hc ho hi hj hx)
  refine ht.trans (card_le_card fun y hy => ?_)
  obtain ⟨hy,he⟩ := adj_mem.mp hy
  exact mem_inter.mpr ⟨hy,by_contra fun hn => h x
    (mem_sdiff.mpr ⟨trace_sub ho hi hj hx,hx'⟩) y (mem_sdiff.mpr ⟨hs hy,hn⟩) he⟩

theorem trace_dist (A B S : Finset V) :
    (toggled (A ∩ S) (B ∩ S)).card = ((A \ B) ∩ S).card + ((B \ A) ∩ S).card := by
  have he : toggled (A ∩ S) (B ∩ S) = ((A \ B) ∩ S) ∪ ((B \ A) ∩ S) := by
    ext
    simp only [mem_toggled,mem_inter,mem_sdiff,mem_union]
    tauto
  rw [he,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_sdiff.mp (mem_inter.mp hy).1).1

theorem Failure.trace_distance (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (h : avoidsEdges H (living W f J \ S))
    (hi : i ∈ J) (hj : j ∈ J) (hn : i ≠ j) :
    2 < (toggled (f i ∩ S) (f j ∩ S)).card := by
  rw [trace_dist]
  by_cases hs : f i \ f j ⊆ S
  · rw [inter_eq_left.mpr hs]
    have := a.trace_three hw hr hc ho hi hj hn
    omega
  by_cases ht : f j \ f i ⊆ S
  · rw [inter_eq_left.mpr ht]
    have := a.trace_three hw hr hc ho hj hi hn.symm
    omega
  have h₁ := a.projection_two hw hr hc ho h hi hj hs
  have h₂ := a.projection_two hw hr hc ho h hj hi ht
  omega

theorem Failure.projected_bound (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (h : avoidsEdges H (living W f J \ S)) :
    J.card * (S.card+1) ≤ 2^S.card :=
  trace_hamming (f:=fun i => f i ∩ S) (fun _ _ => inter_subset_right)
    (fun _ hi _ hj hn => a.trace_distance hw hr hc ho h hi hj hn)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

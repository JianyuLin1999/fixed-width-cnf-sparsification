import FiberProjection
import FiberChance

/-!
# Buying singletons and keeping the tests they miss
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem restrict_rank (hr : ranked H W r) (U : Finset V) : ranked (induced H U) U r := by
  intro E he
  obtain ⟨hm,hs⟩ := mem_filter.mp he
  exact ⟨(hr _ hm).1,hs,(hr _ hm).2.2⟩

theorem restrict_chance (hp : 0 < p) (hu : p < 1) (H : Graph V) (U A Y : Finset V) :
    chance A p H Y ≤ chance A p (induced H U) Y := by
  apply Vertex.avg_le (strict_ray hp).le (ray_lt hu).le
  intro X _
  unfold okay
  split
  next hh =>
    rw [if_pos (show Legal (induced H U) (X ∪ Y) from fun _ h => hh _ (mem_filter.mp h).1)]
  split <;> norm_num

theorem weak_charge (hh : Heavy q T H) (hq : 0 ≤ q)
    (hc : ∀ E ∈ H, ∃ F ∈ G, F.Nonempty ∧ F ⊆ E) :
    T ≤ ∑ F ∈ G, q^F.card := by
  let D := G.filter fun F => F.Nonempty ∧ ∃ E ∈ H, F ⊆ E
  have hd : Covers D H := by
    refine ⟨?_,fun _ h => (mem_filter.mp h).2⟩
    intro E he
    obtain ⟨F,hf,hn,hs⟩ := hc E he
    exact ⟨F,mem_filter.mpr ⟨hf,hn,E,he,hs⟩,hs⟩
  refine (hh D hd).trans ?_
  rw [bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem with_pins (hh : Heavy q T H) (hq : 0 ≤ q)
    (hc : ∀ E ∈ H, E ⊆ W → ∃ F ∈ G, F.Nonempty ∧ F ⊆ E)
    (hs : ∀ E ∈ H, ¬ E ⊆ W → ∃ v ∈ S, v ∈ E) :
    T ≤ q*S.card + ∑ F ∈ G, q^F.card := by
  have hg : ∀ E ∈ H, ∃ F ∈ pins S ∪ G, F.Nonempty ∧ F ⊆ E := by
    intro E he
    by_cases h : E ⊆ W
    · obtain ⟨F,hf,hn,hm⟩ := hc E he h
      exact ⟨F,mem_union_right _ hf,hn,hm⟩
    obtain ⟨v,hv,hm⟩ := hs E he h
    exact ⟨{v},mem_union_left _ (mem_image.mpr ⟨v,hv,rfl⟩),singleton_nonempty _,
      singleton_subset_iff.mpr hm⟩
  refine (weak_charge hh hq hg).trans ?_
  rw [←Erasure.pins_price S q,bill_sum]
  rw [←sum_union_inter]
  have hn : 0 ≤ ∑ F ∈ pins S ∩ G, q^F.card := sum_nonneg fun _ _ => by positivity
  exact le_add_of_nonneg_right hn

theorem restrict_heavy (hb : Based H W) (hh : Heavy q T H) (hq : 0 ≤ q) (A : Finset V) :
    Heavy q (T-q*(W \ A).card) (induced H A) := by
  intro G hg
  rw [bill_sum,sub_le_iff_le_add']
  apply with_pins (W:=A) hh hq
  · intro E he hs
    obtain ⟨F,hf,hu⟩ := hg.1 E (mem_filter.mpr ⟨he,hs⟩)
    exact ⟨F,hf,(hg.2 F hf).1,hu⟩
  intro E he hs
  obtain ⟨v,hv,h⟩ := not_subset.mp hs
  exact ⟨v,mem_sdiff.mpr ⟨(hb E he).2 hv,h⟩,hv⟩

end
end Flagship.Containers.Routing.Fibers

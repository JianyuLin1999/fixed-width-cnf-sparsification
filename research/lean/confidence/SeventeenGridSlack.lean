import SeventeenGridWitness

/-!
# The two ordinary left labels and one exceptional left label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

theorem ordinary (h : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Q ⊆ J) (hk : k ∈ J) (hi : i ∈ Q) (hn : i ∉ B)
    (hb : mass w (living W f Q \ f i) = β)
    (ha : Budget Q (link w (living W f Q) f) (β-1))
    (hm : ∀ S, RowAt f Q S → S.card ≤ 2)
    (ht : B ⊆ Q) (he : B.card = 3)
    (hx : 1 < (B.filter fun j => ∃ v ∈ living W f Q \ f k, v ∉ f j ∧ v ∈ f i).card) :
    mass w ((living W f Q \ f k) \ f i) + ∑ j ∈ B, link w (living W f Q) f i j ≤
      3 * (β-1) := by
  obtain ⟨j,hj,l,hl,hne⟩ := one_lt_card.mp hx
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hl,hl'⟩ := mem_filter.mp hl
  have nij : i ≠ j := fun e => hn (e.symm ▸ hj)
  have nil : i ≠ l := fun e => hn (e.symm ▸ hl)
  let U := living W f Q
  let Y := U \ f k
  let t := link w U f
  have h₁ := witness h ho hi (ht hj) nij hs hk hb hj'
  have h₂ := witness h ho hi (ht hl) nil hs hk hb hl'
  have h₃ : link w Y f i j + link w Y f i l ≤ mass w (Y \ f i) := by
    have hd := link_two (U:=Y) hi (ht hj) (ht hl) nij nil hne (fun _ hv =>
      hm _ (mem_filter.mp (mem_sdiff.mp hv).1).2)
    rw [link,link,if_neg nij,if_neg nil,mass,mass,←sum_union hd]
    exact h.mono (union_subset sdiff_subset sdiff_subset)
  have h₄ : (∑ x ∈ B, t i x) ≤ t i j + t i l + (β-1) := by
    have hp : ({j,l} : Finset I) ⊆ B := insert_subset hj (singleton_subset_iff.mpr hl)
    have hu : ∑ x ∈ B \ {j,l}, t i x ≤ ∑ _x ∈ B \ {j,l}, (β-1) :=
      sum_le_sum fun x hv => ha.cap i hi x (ht (mem_sdiff.mp hv).1)
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hp,he,card_pair hne] at hu
    norm_num at hu
    rw [←sum_sdiff hp,sum_pair hne]
    linarith only [hu]
  change mass w (Y \ f i) + (∑ x ∈ B, t i x) ≤ _
  linarith only [h₁,h₂,h₃,h₄]

theorem exceptional (h : Family W w f T) (hw : ∀ v, 0 < w v)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Q ⊆ J) (hk : k ∈ J)
    (hi : i ∈ A) (ha : A ⊆ Q) (he : A.card = 3)
    (hz : ∀ x ∈ A, ∀ j ∈ A, link w (living W f Q) f x j = 0)
    (hm : ∀ S, RowAt f Q S → S.card ≤ 2)
    (hb : mass w (living W f Q \ f i) = β)
    (hy : ∀ j ∈ Q, ∃ v ∈ living W f Q \ f k, v ∉ f j) :
    mass w ((living W f Q \ f k) \ f i) + ∑ j ∈ Q \ A, link w (living W f Q) f i j ≤
      (β-1) + β := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.erase i).card by rw [card_erase_of_mem hi,he];decide)
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨v,hv,hv'⟩ := hy j (ha hj)
  have hh := left_unique hw hz
  have he' : v ∈ f i := by_contra fun hn =>
    hne (hh v (mem_sdiff.mp hv).1 j hj i hi hv' hn)
  have hx := witness h ho (ha hi) (ha hj) hne.symm hs hk hb ⟨v,hv,hv',he'⟩
  have h₁ : link w (living W f Q \ f k) f i j = 0 := by
    rw [link,if_neg hne.symm]
    have hd : ((living W f Q \ f k) \ f i) \ f j = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨hx,hj'⟩ := mem_sdiff.mp hx
      obtain ⟨hx,hi'⟩ := mem_sdiff.mp hx
      exact hne (hh x (mem_sdiff.mp hx).1 j hj i hi hj' hi')
    simp [hd,mass]
  rw [h₁,hz i hi j hj,add_zero,add_zero] at hx
  refine add_le_add hx ?_
  rw [sum_sdiff_eq_sub ha,sum_eq_zero (hz i hi),sub_zero,←hb]
  exact link_degree_le h (ha hi) fun _ hv => hm _ (mem_filter.mp hv).2

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

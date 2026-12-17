import StarSlice

/-!
# A single charge covers all activated edges with the same designated vertex
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


omit [DecidableEq V] in
theorem head_cover (hs : ∀ E ∈ H, v ∈ E) (hn : H.Nonempty) :
    Covers ({({v} : Finset V)} : Graph V) H := by
  obtain ⟨E,he⟩ := hn
  exact ⟨fun F hf => ⟨_,mem_singleton_self _,singleton_subset_iff.mpr (hs F hf)⟩,
    by simpa only [mem_singleton,forall_eq] using
      And.intro (singleton_nonempty v) (show ∃ F ∈ H, {v} ⊆ F from
        ⟨E,he,singleton_subset_iff.mpr (hs E he)⟩)⟩

theorem star_budget (hk : 0 < k) (hr : ranked H W r) (hk' : r ≤ 2^k)
    (hq : 0 ≤ q) (ha : 4096*k*q ≤ a)
    (hv : v ∈ W) (hs : ∀ E ∈ H, v ∈ E) :
    ∃ G, Covers G H ∧ chance k * chance a * bill q G ≤ q * hit W a H := by
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  have hp := chance_nn ha₀
  rw [star_chance hv hs]
  have hpin : chance k ≤ hit (W.erase v) a (spokes H v) → H.Nonempty →
      ∃ G, Covers G H ∧ chance k * chance a * bill q G ≤ q *
        (chance a * hit (W.erase v) a (spokes H v)) := by
    intro hh hn
    refine ⟨_,head_cover hs hn,?_⟩
    rw [bill_sum,sum_singleton,card_singleton,pow_one]
    calc
      _ = q * (chance a * chance k) := by ring
      _ ≤ _ := by gcongr
  by_cases ht : ∅ ∈ spokes H v
  · apply hpin
    · have hz : okay (spokes H v) = fun _ => 0 := by
        funext X
        exact if_neg (fun h : Legal (spokes H v) X => h ∅ ht (empty_subset _))
      rw [hit,hz,law_const,chance]
      linarith [Real.exp_pos (-(k:ℝ))]
    · obtain ⟨E,he,-⟩ := mem_image.mp ht
      exact ⟨E,he⟩
  have hl : ranked (spokes H v) (W.erase v) (r-1) := by
    intro F hf
    have he : F.Nonempty := nonempty_iff_ne_empty.mpr (fun h => ht (h ▸ hf))
    obtain ⟨E,hm,rfl⟩ := mem_image.mp hf
    refine ⟨he,erase_subset_erase _ (hr E hm).2.1,?_⟩
    rw [card_erase_of_mem (hs E hm)]
    exact Nat.sub_le_sub_right (hr E hm).2.2 _
  have hr₀ : r-1 < 2^k := by
    have : 0 < (2:ℕ)^k := by positivity
    omega
  obtain ⟨G,hg,hh⟩ := optimum hl.base q
  rcases le_total 1 (bill q G) with hm | hm
  · have h' : Heavy q 1 (spokes H v) := fun B hb => hm.trans (hh B hb)
    apply hpin
    · simpa using capped_hit hk hl hr₀ hq ha zero_le_one le_rfl h'
    · obtain ⟨F,hf⟩ := Heavy.has h' zero_lt_one
      obtain ⟨E,he,-⟩ := mem_image.mp hf
      exact ⟨E,he⟩
  obtain ⟨B,hb,hB⟩ := spoke_cover hs hg q
  refine ⟨B,hb,?_⟩
  rw [hB]
  calc
    _ = q * (chance a * (chance k * bill q G)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (capped_hit hk hl hr₀ hq ha (bill_pos hq _) hm hh) hp) hq



end
end Flagship.Containers.Routing

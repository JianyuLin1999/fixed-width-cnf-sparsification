import WordSandwich

/-!
# Minimum prices when an entire projected fibre costs at least one
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable {l : ℕ}

omit [Fintype V] in
theorem subprice {H K : Graph V} (hq : 0 ≤ q) (hs : H ⊆ K) (h : Heavy q a H) :
    Heavy q a K := by
  intro G hg
  let B := G.filter fun F => ∃ E ∈ H, F ⊆ E
  have hb : Covers B H := by
    constructor
    · intro E he
      obtain ⟨F,hf,ht⟩ := hg.1 E (hs he)
      exact ⟨F,mem_filter.mpr ⟨hf,E,he,ht⟩,ht⟩
    · intro F hf
      have h₁ := mem_filter.mp hf
      exact ⟨(hg.2 F h₁.1).1,h₁.2⟩
  apply le_trans (h B hb)
  rw [bill_sum,bill_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem section_price [DecidableEq V] [Nonempty V] {H : Graph V} (hq : 1 ≤ q)
    (h : ∀ A, Legal H A → a ≤ ((univ \ A).card:ℝ)) : Heavy q (q*a) H := by
  intro G hg
  have he : ∀ F : Finset V, ∃ x, F ∈ G → x ∈ F := by
    intro F
    by_cases hf : F ∈ G
    · obtain ⟨x,hx⟩ := (hg.2 F hf).1
      exact ⟨x,fun _ => hx⟩
    · obtain ⟨x⟩ := ‹Nonempty V›
      exact ⟨x,fun hf' => (hf hf').elim⟩
  choose p hp using he
  have hu : Legal H (univ \ G.image p) := by
    intro E hE hsub
    obtain ⟨F,hf,ht⟩ := hg.1 E hE
    exact (mem_sdiff.mp (hsub (ht (hp _ hf)))).2 (mem_image_of_mem p hf)
  have ha : a ≤ G.card := by
    apply le_trans (h _ hu)
    apply Nat.cast_le.mpr
    exact le_trans (card_le_card (show univ \ (univ \ G.image p) ⊆ G.image p by
      intro x hx
      by_contra hf
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨mem_univ x,hf⟩))) card_image_le
  apply le_trans (mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ q))
  rw [bill_sum,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun F hf => by
    simpa using pow_le_pow_right₀ hq (show 1 ≤ F.card from card_pos.mpr (hg.2 F hf).1)

theorem large_section [DecidableEq V] [Nonempty V] {H : Graph V}
    (hl : 0 < l) (hq : 1 ≤ q*l)
    (h : ∀ A, Legal H A → a ≤ ((univ \ A).card:ℝ)) :
    Heavy q (q*l*a) (blow H l) := by
  intro G hg
  obtain ⟨B,hB,hc⟩ := project_price hl (zero_le_one.trans hq) hg
  rw [mul_div_cancel_right₀ _ (by positivity : (l:ℝ) ≠ 0)] at hc
  exact le_trans (section_price hq h B hB) hc

end
end Flagship.Containers.Routing.Sprinkle.Words

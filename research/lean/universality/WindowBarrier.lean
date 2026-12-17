import WindowTarget

/-!
# The uncovered vertices obstruct universality with sharp residue dependence
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem window_barrier (hu : UniversalOn G m Δ)
    (hne : ∀ E ∈ pairs n, E ⊆ unhit Δ G → E ∉ G) :
    isolatedCount Δ G ≤ n-m+extra m Δ := by
  obtain ⟨S,R,hs,hr,hc,hu⟩ := fillTest_copy hu
  have h₀ : (unhit Δ G \ S).card ≤ n-m := by
    have h := card_le_card (sdiff_subset_sdiff (subset_univ (unhit Δ G)) (Subset.refl S))
    simpa only [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin,hs] using h
  rw [isolatedCount,←card_sdiff_add_card_inter _ S]
  refine Nat.add_le_add h₀ ?_
  unfold extra
  split
  · exact (card_le_card hu).trans (by omega)
  by_contra! h
  obtain ⟨E,he⟩ := powersetCard_nonempty.mpr (show 2 ≤ (unhit Δ G ∩ S).card from h)
  obtain ⟨he,hk⟩ := mem_powersetCard.mp he
  exact hne E (mem_powersetCard.mpr ⟨subset_univ _,hk⟩) (he.trans inter_subset_left)
    (hc (mem_powersetCard.mpr ⟨he.trans hu,hk⟩))

def lonelyEdges (Δ : ℕ) (G : Host n) : ℝ :=
  ∑ E ∈ pairs n, mark ({E} ⊆ G)*shield complete (touches Δ E) G

theorem lonely_mean (hp : 0 ≤ p) (hp' : p ≤ 1) (n Δ : ℕ) :
    coin (pairs n) p (lonelyEdges Δ) ≤ p * binPrice (pairs n) p (isolatedCount Δ) 2 := by
  unfold lonelyEdges
  rw [coin_sum _ _ _ (fun E G => mark ({E} ⊆ G)*shield complete (touches Δ E) G),
    choose_mean,mul_sum]
  refine sum_le_sum fun E hE => ?_
  simpa only [card_singleton,pow_one] using
    pin_anti hp hp' (singleton_subset_iff.mpr hE) (shield_anti complete (touches Δ E))

theorem barrier_bound (m Δ : ℕ) (G : Host n) :
    mark (UniversalOn G m Δ) ≤ mark (isolatedCount Δ G ≤ n-m+extra m Δ) + lonelyEdges Δ G := by
  have hn (E) (_ : E ∈ pairs n) : 0 ≤ mark ({E} ⊆ G)*shield complete (touches Δ E) G := by
    rw [shield_set]
    exact mul_nonneg (mark_nonneg _) (mark_nonneg _)
  have h₀ : 0 ≤ lonelyEdges Δ G := sum_nonneg hn
  by_cases hu : UniversalOn G m Δ
  · by_cases he : ∀ E ∈ pairs n, E ⊆ unhit Δ G → E ∉ G
    · simp [mark,hu,window_barrier hu he,h₀]
    push Not at he
    obtain ⟨E,hE,he,hg⟩ := he
    have h₁ : 1 ≤ lonelyEdges Δ G := by
      refine le_trans ?_ (single_le_sum hn hE)
      rw [shield_set]
      simp [mark,hg,he]
    rw [mark,if_pos hu]
    exact le_add_of_nonneg_of_le (mark_nonneg _) h₁
  rw [mark,if_neg hu]
  exact add_nonneg (mark_nonneg _) h₀

theorem universality_ceiling (hp : 0 ≤ p) (hp' : p ≤ 1) (n m Δ : ℕ) :
    (coin (pairs n) p fun G => mark (UniversalOn G m Δ)) ≤
      (coin (pairs n) p fun G => mark (isolatedCount Δ G ≤ n-m+extra m Δ))
        + p * binPrice (pairs n) p (isolatedCount Δ) 2 := by
  refine le_trans (coin_mono hp hp' (fun G _ => barrier_bound m Δ G)) ?_
  rw [coin_plus]
  exact add_le_add le_rfl (lonely_mean hp hp' n Δ)


end
end Flagship.Containers.Routing.Universality.Pivot

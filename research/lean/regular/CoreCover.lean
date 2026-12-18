import CoreStars

/-!
# An integral cover obtained by paying once per vertex link
-/
namespace Flagship.Containers.Routing.Regular
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {α β γ c₀ θ B₀ : ℝ}
open RatioBound

theorem probability_nn (ht : 0 ≤ t) (K : Graph V) (W : Finset V) (v : V) :
    0 ≤ blockedProb K W t v :=
  div_nonneg (law_nn ht (fun X => by unfold Shadow.stops Shadow.bit;split <;> norm_num) W)
    (accept_nonneg ht _ _)

theorem cover_star (hc : LinkBound V r q p) (hq : 0 ≤ q) (hp : 0 < p)
    (hi : Interior K W p t) (hv : v ∈ W) (ha : A ⊆ trim K) (hr : ranked A W r) :
    ∃ G, Covers G (around A v) ∧ bill q G ≤ 2*q*blockedProb K W t v := by
  have h₀ : 0 ≤ blockedProb K W t v := probability_nn (by linarith [hi.first]) K W v
  have h₁ : around A v ⊆ A := filter_subset _ _
  have h₂ : ∀ E ∈ around A v, v ∈ E := fun _ he => (mem_filter.mp he).2
  by_cases hn : (around A v).Nonempty
  · rcases hc W K t hi v hv _ (h₁.trans ha) (fun E he => hr E (h₁ he)) h₂ with h|⟨G,hg,h⟩
    · refine ⟨_,head_cover h₂ hn,?_⟩
      rw [bill_sum,sum_singleton,card_singleton,pow_one]
      linarith [mul_le_mul_of_nonneg_left h hq]
    · obtain ⟨B,hb,he⟩ := spoke_cover h₂ hg q
      exact ⟨B,hb,by rw [he];linarith [mul_le_mul_of_nonneg_left h hq]⟩
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,by simp [Covers],by rw [bill_none];positivity⟩

theorem link_payment (hc : LinkBound V r q p) (hq : 0 ≤ q) (hp : 0 < p)
    (hi : Interior K W p t) (ha : A ⊆ trim K) (hr : ranked A W r) :
    ∃ G, Covers G A ∧ bill q G ≤ 2*q*instant K W t := by
  choose! G hg he using fun v (hv : v ∈ W) => cover_star hc hq hp hi hv ha hr
  refine ⟨W.biUnion G,combine_points (point_stars hr) hg,?_⟩
  rw [←hi.sum hp,mul_sum]
  exact (combine_graphs hq W G).trans (sum_le_sum he)

omit [DecidableEq V] in
theorem through (ha : Covers A H) (hg : Covers G A) : Covers G H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := ha.1 E he
    obtain ⟨T,ht,hT⟩ := hg.1 F hf
    exact ⟨T,ht,hT.trans hs⟩
  · intro T ht
    obtain ⟨hn,F,hf,hs⟩ := hg.2 T ht
    obtain ⟨_,E,he,h⟩ := ha.2 F hf
    exact ⟨hn,E,he,hs.trans h⟩

theorem integral (hc : LinkBound V r q p) (hq : 0 ≤ q) (hp : 0 < p)
    (hr : ranked H W r) :
    ∃ G, Covers G H ∧ p * bill q G ≤ 4*q * D H W p ∅ := by
  obtain ⟨K,t,he,hi,_,hb⟩ := choose_time hp hr.base
  obtain ⟨ha,hA⟩ := minimal_cover hi.base he hr
  obtain ⟨G,hg,h⟩ := link_payment hc hq hp hi (show needed K H ⊆ trim K from filter_subset _ _) hA
  exact ⟨G,through ha hg,by linarith
    [mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_left hb hq]⟩

end
end Flagship.Containers.Routing.Regular

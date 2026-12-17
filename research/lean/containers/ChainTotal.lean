import ChainSplit

/-!
# From the pressure at one intensity to a price bound without rank
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem by_head (hn : ChainOnEdges H) (hh : Based H W) (hs : ∀ E ∈ H, v ∈ E) (hv : v ∈ W)
    (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 < q) (hr : b*q ≤ chance a * chance b) :
    ∃ G, Covers G H ∧ chance b * bill q G ≤ q * law W a (fun X => fired H (insert v X)) := by
  have hh₁ : hit (W.erase v) a (spokes H v) = law W a (fun X => fired H (insert v X)) := by
    apply mul_left_cancel₀ (chance_pos ha).ne'
    rw [←star_chance hv hs,notice hv hs]
  rw [←hh₁]
  rcases H.eq_empty_or_nonempty with he|he
  · subst H
    refine ⟨∅,own_cover (by simp),?_⟩
    have hz : okay (spokes (∅ : Graph V) v) = fun _ => 1 := by
      funext X
      simp [okay,Legal,spokes]
    rw [bill_none,hit,hz,law_const]
    simp
  exact rooted hs he hh ha.le hb hq.le
    (fun hx => (hn.link hs).pays (link_base hh hx) ha.le hb hq hr)

theorem pressure_chain {J : V → Graph V} (hj : Points W H J)
    (hn : ChainOnEdges H) (hh : Based H W)
    (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 < q) (hr : b*q ≤ chance a * chance b) :
    ∃ G, Covers G H ∧ chance b * bill q G ≤ q * pressure W a J := by
  have hc (v : V) (hv : v ∈ W) := by_head
    (hn.smaller (show J v ⊆ H from fun E he => (hj.2 v hv E he).2))
    (W:=W) (fun E he => hh E (hj.2 v hv E he).2)
    (fun E he => (hj.2 v hv E he).1) hv ha hb hq hr
  choose! G hg hm using hc
  refine ⟨_,combine_points hj hg,?_⟩
  refine (mul_le_mul_of_nonneg_left (combine_graphs hq.le W G) (chance_nn hb)).trans ?_
  unfold pressure alerts
  rw [law_sum W (fun v X => fired (J v) (insert v X)),mul_sum,mul_sum]
  exact sum_le_sum hm

theorem chain_price (h : ChainOnEdges H) (hh : Based H W)
    (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 < q) (hr : b*q ≤ chance a * chance b)
    (ht : a < t) :
    ∃ G, Covers G H ∧
      (t-a) * chance b * bill q G ≤ 2*q * (loss (odds t) H W - loss (odds a) H W) := by
  obtain ⟨J,hj,hu⟩ := exposed_interval h.exposed hh ha ht
  obtain ⟨G,hg,hc⟩ := pressure_chain hj h hh ha hb hq hr
  refine ⟨G,hg,?_⟩
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.le)).trans ?_
  rw [mul_left_comm,mul_comm 2 q,mul_assoc q]
  exact mul_le_mul_of_nonneg_left hu hq.le

end Shadow

end
end Flagship.Containers.Routing

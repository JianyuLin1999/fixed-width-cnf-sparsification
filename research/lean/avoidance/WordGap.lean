import WordPower

/-!
# Simultaneous failure of a constant bound for avoidance and cover cost
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

def Jump [DecidableEq V] (H : Graph V) (m k : ℕ) (t s c q ε : ℝ) : Prop :=
  let G := rare H univ ∅ t c k
  Based H univ ∧
  (∀ E ∈ H, E.card = m*k) ∧
  (∀ A : Finset V, A.card ≤ k → Legal H A ∧ ∃ E ∈ H, A ⊆ E) ∧
  (∀ A ∈ G, A.card = k) ∧
  (∃ B, Covers B H ∧ bill q B = q * (Fintype.card V / (k:ℝ))) ∧
  D H univ t ∅ ≤ t * (Fintype.card V / (k:ℝ)) ∧
  Heavy q ((1-ε)*q*Fintype.card V) G ∧
  (1-ε)*s*Fintype.card V ≤ D G univ s ∅

theorem gap [AddGroup J] [Nontrivial J]
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1/8) (hq : 0 < q) (hq' : q < 1)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hm : scale (Fintype.card J) s c q ε ≤ (Fintype.card ι:ℝ)) :
    Jump (test ι J) (Fintype.card ι) (Fintype.card J) t s c q ε := by
  obtain ⟨hm₁,hm₂,hm₃,hm₄⟩ := scales hs hc hq he hm
  have hr := ready_size (ι:=ι) (J:=J) hm₁ (hs.le.trans hst) ht
    (hm₂.trans (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _)))
  have hi : 0 < Fintype.card ι := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hi
  let e : ι × J := (i,0)
  have ha (A : Finset (ι → J)) (h : Legal (reduced ι J t c) A) :=
    legal_size hr hc (show c ≤ 1 by linarith)
      (show 0 < c^Fintype.card J / 4 by positivity) hm₃ (by linarith) hm₄ h
  refine ⟨?_,?_,?_,?_,?_,small_D e hr.ht,
    pay_cost good hq hq' (min_le_right _ _) ha,
    pay_prob good hs (hst.trans ht) he he' (min_le_left _ _) ha⟩
  · intro E hE
    refine ⟨card_pos.mp ?_,subset_univ E⟩
    rw [(mem_test.mp hE).1]
    exact Nat.zero_lt_of_lt (full_count hr)
  · intro E hE
    exact (mem_test.mp hE).1.trans (Fintype.card_prod ι J)
  · intro A hA
    exact ⟨of_small (hA.trans_lt (full_count hr)),extend hr.hm hr.hn hA⟩
  · exact fun _ hA => reduced_uniform hr hc.le hc' hA
  · obtain ⟨B,hB,hh⟩ := cheap hr.hm hr.hn e q
    rw [real_cell] at hh
    exact ⟨B,hB,hh⟩

theorem word_example (hk : 2 ≤ k)
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1/8) (hq : 0 < q) (hq' : q < 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hm : scale k s c q ε ≤ (m:ℝ)) :
    Jump (test (Fin m) (Fin k)) m k t s c q ε := by
  let : NeZero k := ⟨by omega⟩
  let : k.AtLeastTwo := ⟨hk⟩
  have hh := gap (ι:=Fin m) (J:=Fin k) hs hst ht hc hc' hq hq' he he'
    (by simpa only [Fintype.card_fin] using hm)
  simp only [Fintype.card_fin] at hh
  convert hh using 1

end
end Flagship.Containers.Routing.Sprinkle.Words

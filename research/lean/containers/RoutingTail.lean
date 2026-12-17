import RoutingMaps

/-!
# A dimension-free transfer of exponential avoidance estimates to simultaneous maps
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


/-- The maps are defined on all sets and constrained only on independent inputs inside W.
The fingerprints that occur are their attained values. -/
def Maps (H : Graph V) (W : Finset V) (q δ κ : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, I ⊆ W → Legal H I →
    f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ W ∧ (f I).card ≤ κ*q*W.card/δ ∧
      Costs q δ (induced H (g (f I))) (g (f I))

/-- Here p/(1-p) = κq. This is an explicit hypothesis, not an assumption of the library. -/
def Avoidance (V : Type*) (r : ℕ) (q κ b : ℝ) : Prop :=
  ∀ (W : Finset V) (A : Graph V), (∀ E ∈ A, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ r) →
    ∃ G, Covers G A ∧ κ * Fragments.price (fun _ => q) G ≤ b * loss (κ*q) A W

omit [DecidableEq V] in
theorem to_gaps (hk : 0 < κ) (hb : 0 < b) (hq : 0 < q) (hd : 0 < δ)
    (h : Avoidance V r q κ b) : SmallGaps V r (κ*q) q (δ/b) δ := by
  intro W A ha hl
  obtain ⟨G,hg,hm⟩ := h W A ha
  refine ⟨G,hg,le_of_mul_le_mul_left ?_ hk⟩
  have h₀ : Real.log (1+κ*q) ≤ κ*q := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+κ*q by positivity)]
  calc
    _ ≤ _ := hm
    _ ≤ b * (δ/b * Real.log (1+κ*q) * W.card) := mul_le_mul_of_nonneg_left hl hb.le
    _ ≤ b * (δ/b * (κ*q) * W.card) := by gcongr
    _ = κ * (δ*q*W.card) := by field_simp

theorem from_gaps (hk : 0 < κ) (hb : δ ≤ b) (hq : 0 < q) (hd : 0 < δ)
    (h : SmallGaps V r (κ*q) q (δ/b) δ) (hr : ∀ E ∈ H, E.card ≤ r)
    (W : Finset V) : Maps H W q δ (b*κ) := by
  have hp := hd.trans_le hb
  have hu : δ/b ≤ 1 := (div_le_one hp).mpr hb
  obtain ⟨f,g,hr'⟩ := route (mul_pos hk hq) hq.le hd.le hu h hr (disjoint_empty_left W)
    (b := κ*q*W.card) (by simpa using initial_bound (mul_pos hk hq).le H W)
  refine ⟨f,g, fun I hi hs => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hr' I hs (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂, by simpa using h₃, (le_div_iff₀ hd).mpr ?_,h₅⟩
  calc
    _ = b * (δ/b * (f I).card) := by field_simp
    _ ≤ b * (κ*q*W.card) := mul_le_mul_of_nonneg_left h₄ hp.le
    _ = _ := by ring

theorem trivial_maps (hq : 0 ≤ q) (hd : 0 < δ) (h : δ ≤ κ*q) (H : Graph V)
    (W : Finset V) : Maps H W q δ κ := by
  refine ⟨id,id, fun I hi hs => ⟨Subset.rfl,Subset.rfl,hi,(le_div_iff₀ hd).mpr ?_,?_⟩⟩
  · rw [mul_comm]
    exact mul_le_mul h (Nat.cast_le.mpr (card_le_card hi)) (by positivity) (hd.le.trans h)
  · have hh : induced H I = ∅ := by
      apply eq_empty_of_forall_notMem
      intro E he
      exact hs E (mem_filter.mp he).1 (mem_filter.mp he).2
    change Costs q δ (induced H I) I
    rw [hh]
    refine ⟨∅,by simp [Covers],?_⟩
    simp only [Fragments.price,sum_empty]
    positivity

/-- The required avoidance bound is only used in the regime with κq < δ/b. -/
theorem transfer (hk : 0 < κ) (hb : δ ≤ b) (hq : 0 < q) (hd : 0 < δ)
    (h : κ*q < δ/b → Avoidance V r q κ b) (hr : ∀ E ∈ H, E.card ≤ r)
    (W : Finset V) : Maps H W q δ (b*κ) := by
  have hp := hd.trans_le hb
  rcases lt_or_ge (κ*q) (δ/b) with h₀ | h₀
  · exact from_gaps hk hb hq hd (to_gaps hk hp hq hd (h h₀)) hr W
  · apply trivial_maps hq.le hd
    rw [mul_assoc,mul_comm b]
    exact (div_le_iff₀ hp).mp h₀

end
end Flagship.Containers.Routing

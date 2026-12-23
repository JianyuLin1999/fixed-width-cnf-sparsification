import ShallowStars

/-!
# A sufficient bound on the stars inside a pivotal intersection
-/
namespace Flagship.Containers.Routing.Traces
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G : Graph V} {W X C U E F S T Z : Finset V} {v : V}
variable {q p x y t a b c w D δ : ℝ} {m d k n i j : ℕ}


/-- Total cost of all possible deletions from a single pivotal intersection. -/
def kernel (H : Graph V) (q w : ℝ) (C : Finset V) :=
  w * ∑ F ∈ C.powerset.erase ∅, fee q H F / w^F.card

theorem identity (hb : Based H W) (ha : 0 < a) (q : ℝ) :
    law W a (fun Z => kernel H q (odds a) (core H Z)) =
    odds a * law W a (fun X => okay H X * ∑ F ∈ live H X, fee q H F) := by
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have h := transport hb (odds a) (fun F => fee q H F / (odds a)^F.card)
  simp only [mul_div_cancel₀ _ (pow_ne_zero _ hw.ne')] at h
  unfold kernel
  rw [law_scale]
  simp only [law,h]

theorem local_price (hb : Based H W) (hq : 0 ≤ q) (ha : 0 < a)
    (hm : ∀ Z ⊆ W, kernel H q (odds a) (core H Z) ≤ c * (core H Z).card) :
    ∃ G, Covers G H ∧ bill q G ≤ c * instant H W a := by
  have hw : 0 < odds a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have h := law_mono (W:=W) ha.le hm
  rw [identity hb ha, law_scale,core_total hb ha] at h
  have hle : law W a (fun X => okay H X * ∑ F ∈ live H X, fee q H F) ≤
      accept W a (Legal H) * (c * instant H W a) :=
    le_of_mul_le_mul_left (h.trans_eq (by ring)) hw
  obtain ⟨X,hx,hC⟩ := choose_mean hb ha.le (g:=fun X => ∑ F ∈ live H X, fee q H F) hle
  obtain ⟨G,hg,hg'⟩ := assembly hb hq (residual_cover hx)
  exact ⟨G,hg,hg'.trans hC⟩

theorem interval_price (hb : Based H W) (hq : 0 ≤ q) (hb' : 0 < b) (ht : b < t)
    (hm : ∀ a, b ≤ a → a ≤ t → ∀ Z ⊆ W,
        kernel H q (odds a) (core H Z) ≤ c * (core H Z).card) :
    ∃ G, Covers G H ∧ (t-b) * bill q G ≤
      c * (loss (odds t) H W - loss (odds b) H W) := by
  have hf (u) (hu : b ≤ u) := loss_rate (fun E he => (hb E he).1) (hb'.trans_le hu) W
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => loss (odds x) H W) (instant H W) ht
    (fun x hx => (hf _ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hf x hx.1.le)
  obtain ⟨G,hg,hp⟩ := local_price hb hq (hb'.trans hu.1) (hm _ hu.1.le hu.2.le)
  refine ⟨G,hg,?_⟩
  rw [he,←mul_div_assoc] at hp
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr ht)).mp hp

end
end Flagship.Containers.Routing.Traces

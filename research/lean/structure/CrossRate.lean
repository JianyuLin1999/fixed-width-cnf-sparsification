import CrossAverage

/-!
# Uniform control of the cover price by the derivative
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


def Good (V : Type*) [DecidableEq V] (d m : ℕ) (q a : ℝ) : Prop :=
  ∀ (H : Graph V) (W : Finset V), Based H W → Sparse H d → Depth H m →
    Pays H W q a 2

theorem at_time (hb : Based H W) (ha : 0 < a) (hq : 0 < q)
    (hs : Sparse H d) (hc : 4*d*q ≤ a) (hd : Depth H (m+1))
    (ih : Good V d m q a) :
    ∃ G, Covers G H ∧ bill q G ≤ 3*q * instant H W a := by
  obtain ⟨X,hx,hh⟩ := two_costs hb ha hq hs hc
  let J := choices H X
  have hj (v) : J v ⊆ H := filter_subset _ _
  have ht (v) : ∀ E ∈ J v, v ∈ E := fun E he => (mem_filter.mp he).2.1
  have hw (v) : Based (J v) W := fun E he => hb E (hj v he)
  have hp (v) (hv : v ∈ W) := via_spoke (hw v) (ht v) hv ha hq
    (fun he => ih _ _ (link_base (hw v) he)
      (by rw [stars]; exact (hs.smaller (hj v)).drop _)
      ((hd.smaller (hj v)).step (ht v)))
  choose! G hg hm using hp
  let A := W.biUnion G
  have he : 3/4 * bill q A ≤ q * pressure W a J := by
    refine (mul_le_mul_of_nonneg_left (combine_graphs hq.le W G) (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
    unfold pressure alerts
    rw [law_sum W (fun v X => fired (J v) (insert v X)),mul_sum,mul_sum]
    exact sum_le_sum hm
  have hu : bill q (extra H X ∪ A) ≤ bill q (extra H X) + bill q A := by
    simp only [bill_sum,←sum_union_inter (s₁:=extra H X) (s₂:=A)]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  refine ⟨_,join hb hx hg,?_⟩
  change bill q (extra H X ∪ A) ≤ _
  change 3/4 * bill q (extra H X) + q * pressure W a J ≤ _ at hh
  linarith

theorem on_interval (hb : Based H W) (hq : 0 < q)
    (hs : Sparse H d) (hd : Depth H (m+1))
    (hb' : 0 < b) (hc : 4*d*q ≤ b) (ht : b < t)
    (ih : ∀ u, b ≤ u → u ≤ t → Good V d m q u) :
    ∃ G, Covers G H ∧ (t-b) * bill q G ≤
      3*q * (loss (odds t) H W - loss (odds b) H W) := by
  have hf (u) (hu : b ≤ u) := loss_rate (fun E he => (hb E he).1) (hb'.trans_le hu) W
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun x => loss (odds x) H W) (instant H W) ht
    (fun x hx => (hf _ hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hf x hx.1.le)
  obtain ⟨G,hg,hp⟩ := at_time hb (hb'.trans hu.1) hq hs (hc.trans hu.1.le) hd (ih u hu.1.le hu.2.le)
  refine ⟨G,hg,?_⟩
  rw [he,←mul_div_assoc] at hp
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr ht)).mp hp

end
end Flagship.Containers.Routing.Cross

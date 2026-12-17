import RoutingDrop

/-!
# Reducing integral-cover containers to a bound for the loss of a finite downset
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


def Costs (q δ : ℝ) (H : Graph V) (W : Finset V) : Prop :=
  ∃ G, Covers G H ∧ Fragments.price (fun _ => q) G ≤ δ*q*W.card

def SmallGaps (V : Type*) (r : ℕ) (t q β δ : ℝ) : Prop :=
  ∀ (W : Finset V) (A : Graph V), (∀ E ∈ A, E.Nonempty ∧ E ⊆ W ∧ E.card ≤ r) →
    loss t A W ≤ β * Real.log (1+t) * W.card → Costs q δ A W

def Routed (q δ β b : ℝ) (H : Graph V) (S W : Finset V) : Prop :=
  ∃ f g : Finset V → Finset V, ∀ I, Legal H I → S ⊆ I → I ⊆ S ∪ W →
    S ⊆ f I ∧ f I ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ⊆ S ∪ W ∧
    β * (f I).card ≤ b ∧ Costs q δ (induced H (g (f I))) (g (f I))

theorem at_leaf (hq : 0 ≤ q) (hd : 0 ≤ δ) (hb : β * S.card ≤ b)
    (h : Costs q δ (residual H S W) W) : Routed q δ β b H S W := by
  obtain ⟨G,hg,hc⟩ := h
  exact ⟨fun _ => S, fun _ => S ∪ W, fun _ _ hs hw => ⟨Subset.rfl,hs,hw,Subset.rfl,hb,G,
    lift_cover hg,hc.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card subset_union_right)) (by positivity))⟩⟩

theorem fork (hv : v ∈ W)
    (ha : Routed q δ β b H (insert v S) (W.erase v))
    (hc : Routed q δ β b H S (W.erase v)) : Routed q δ β b H S W := by
  obtain ⟨f,g,ha⟩ := ha
  obtain ⟨j,k,hc⟩ := hc
  refine ⟨fun I => if v ∈ I then f I else j I,
    fun T => if v ∈ T then g T else k T, fun I hi hs hw => ?_⟩
  dsimp only
  by_cases h : v ∈ I
  · have hu : insert v S ∪ W.erase v = S ∪ W := by
      rw [insert_union,←union_insert,insert_erase hv]
    obtain ⟨ha,hb,he,hd,hz,hg⟩ := ha I hi (insert_subset h hs) (by rwa [hu])
    rw [if_pos h,if_pos (ha (mem_insert_self _ _))]
    rw [hu] at hd
    exact ⟨(subset_insert _ _).trans ha,hb,he,hd,hz,hg⟩
  · have hu : I ⊆ S ∪ W.erase v :=
      cut.mp (subset_erase.mpr ⟨cut.mpr hw, fun hm => h (mem_sdiff.mp hm).1⟩)
    obtain ⟨ha,hb,he,hd,hz,hg⟩ := hc I hi hs hu
    rw [if_neg h,if_neg (fun hm => h (hb hm))]
    exact ⟨ha,hb,he,hd.trans (union_subset_union_right (erase_subset _ _)),hz,hg⟩

theorem yes_budget (hb : β ≤ 1) (hvs : v ∉ S)
    (h : sectionMass t H S W ≤ Real.exp (b-β*S.card))
    (hv : sectionMass t H (insert v S) (W.erase v) ≤ (1-β)*sectionMass t H S W) :
    sectionMass t H (insert v S) (W.erase v) ≤ Real.exp (b-β*(insert v S).card) := by
  rw [card_insert_of_notMem hvs,Nat.cast_add,Nat.cast_one,
    show b-β*(S.card+1) = -β + (b-β*S.card) by ring, Real.exp_add]
  have h1 : 1-β ≤ Real.exp (-β) := by linarith [Real.add_one_le_exp (-β)]
  exact hv.trans ((mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb)).trans
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

theorem route (ht : 0 < t) (hq : 0 ≤ q) (hd : 0 ≤ δ) (hb : β ≤ 1)
    (hyp : SmallGaps V r t q β δ) (hr : ∀ E ∈ H, E.card ≤ r)
    (hdj : Disjoint S W) (h : sectionMass t H S W ≤ Real.exp (b-β*S.card)) :
    Routed q δ β b H S W := by
  induction W using Finset.strongInductionOn generalizing S with
  | _ W ih =>
    by_cases hs : Legal H S
    case neg => exact ⟨id,id,fun I hi hi' => False.elim (hs (hi.mono hi'))⟩
    rcases le_or_gt (loss t (residual H S W) W) (β * Real.log (1+t) * W.card) with hl|hl
    · have hb' := Real.one_le_exp_iff.mp ((at_least_one ht.le hs W).trans h)
      exact at_leaf hq hd (sub_nonneg.mp hb') (hyp _ _ (residual_ok hs hr) hl)
    obtain ⟨v,hv,hy⟩ := drop ht hb hs hl
    have he := Disjoint.mono_right (erase_subset v W) hdj
    have hvs : v ∉ S := disjoint_right.mp hdj hv
    exact fork hv (ih _ (erase_ssubset hv) (disjoint_insert_left.mpr ⟨notMem_erase _ _, he⟩)
      (yes_budget hb hvs h hy))
      (ih _ (erase_ssubset hv) he ((no_decreases ht.le _ _ _ _).trans h))

end
end Flagship.Containers.Routing

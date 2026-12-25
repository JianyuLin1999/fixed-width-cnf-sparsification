import EdgeEquality
import WindowFingerprint

/-!
# The optimal multiplier for rank at most two
-/
namespace Flagship.Containers.Routing.Window.Binary
open Finset Function Fragments Profile Precision Pivotal Real
open scoped Classical FinsetFamily
noncomputable section
universe u
variable {V : Type u} [DecidableEq V] {H G : Graph V} {W S : Finset V}
variable {a b c k κ p q t x y δ : ℝ}

omit [DecidableEq V] in
theorem fixed (hr : ranked H W 2) (hq : 0 < q) (ht : 0 < t) :
    Dloss H W (fun _ => q) t = Flagship.Containers.Routing.loss (odds (t*q)) H W := by
  rw [Dloss,survive,constant_weight,(log_okay (fun E hE => (hr E hE).1)
    (mul_pos ht hq).le W).2,neg_neg]

omit [DecidableEq V] in
theorem sufficient (hk : 0 < κ) (hb : 0 ≤ b)
    (h : κ ≤ b*(κ-Dyad.Exact.rebate κ)) (hq : 0 < q) :
    Intensity V 2 q κ b := by
  classical
  intro W H hr
  have ha : ranked H W 2 := hr
  obtain ⟨G,hg,hc⟩ := Precision.optimum ha.base (fun _ => hq)
  have he := Dyad.Exact.loss ha (fun _ => hq) hk.le hc
  rw [fixed ha hq hk] at he
  refine ⟨G,hg,?_⟩
  exact (mul_le_mul_of_nonneg_right h (Precision.nn (fun _ => hq) G)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hb)

theorem necessary (hk : 0 < κ) (h : Intensity (ULift.{u} Bool) 2 1 κ b) :
    κ ≤ b*(κ-Dyad.Exact.rebate κ) := by
  let L : Finset (ULift.{u} Bool) := {⟨true⟩}
  let R : Finset (ULift.{u} Bool) := {⟨false⟩}
  have hd : Disjoint L R := by simp [L,R]
  have hl : ∑ _ ∈ L, (1:ℝ) = 1 := by simp [L]
  have hr : ∑ _ ∈ R, (1:ℝ) = 1 := by simp [R]
  have hu : ranked (singles L ⊻ singles R) (L ∪ R) 2 :=
    joined_rank hd (sites_rank L) (sites_rank R)
  have hc := Dyad.Exact.block_cost (fun _ => one_pos) hd hl hr
  have hv := Dyad.Exact.block_law hk.le hd hl hr
  obtain ⟨G,hg,he⟩ := h _ _ hu
  change κ * Fragments.price (fun _ => 1) G ≤ b * Flagship.Containers.Routing.loss (odds (κ*1)) _ _ at he
  rw [←fixed hu one_pos hk,Dloss,hv,log_exp,neg_neg] at he
  exact (le_mul_of_one_le_right hk.le (hc G (to_hits hg))).trans he

theorem multiplier (hk : 0 < κ) (hb : 0 ≤ b) :
    (∀ (U : Type u) [Fintype U] (q : ℝ), 0 < q → Intensity U 2 q κ b) ↔
      κ ≤ b*(κ-Dyad.Exact.rebate κ) :=
  ⟨fun h => necessary hk (h _ 1 one_pos),fun h _ _ _ hq => sufficient hk hb h hq⟩

theorem estimate (hk : 0 < κ) :
    Estimate.{u} 2 κ ↔ κ ≤ 4*(κ-Dyad.Exact.rebate κ) :=
  (equivalence hk).1.trans (multiplier hk (by norm_num))

theorem critical (hk : 0 < κ) :
    Thin.{u} 2 κ ↔ κ ≤ 4*(κ-Dyad.Exact.rebate κ) :=
  (equivalence hk).2.trans (estimate hk)

end
end Flagship.Containers.Routing.Window.Binary

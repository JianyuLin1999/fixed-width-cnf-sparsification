import DecisionLength
import BarrierTail

/-!
# Local covers without an unproved avoidance hypothesis
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Decision
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {t β q δ : ℝ} {r : ℕ}
open RatioBound.Barrier
variable {l h : ℕ} {a : ℝ}

theorem clipped [Fintype V] (hh : 1 ≤ h) (hq : 0 < q) (ha : 0 < a)
    (hs : multiplier l h * q ≤ a) (hr : ranked H W (2^h)) :
    ∃ G, Covers G H ∧ min ((2:ℝ)^l/3) (bill q G) ≤ 3*(q/a)*loss (odds a) H W := by
  obtain ⟨m,hm⟩ := exists_nat_gt a
  have hm' : 0 < m := by exact_mod_cast ha.trans hm
  have hu : ranked (blow H m) (W ×ˢ univ) (2^h) := fun _ hx => within hx hr
  have hp : multiplier l h * (q/m) ≤ a/m := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hs (by positivity)
  obtain ⟨J,hj,hb⟩ := RatioBound.Barrier.comparison (M := (2:ℝ)^l/3) hh (by positivity) hp
    ((div_le_one (by positivity)).mpr hm.le) (by positivity) (by linarith) hu
  rw [Sprinkle.start_loss hu.base (by positivity),odds,preserve hm',
    show q/m/(a/m) = q/a by field_simp] at hb
  obtain ⟨G,hg,hb'⟩ := project_price hm' hq.le hj
  exact ⟨G,hg,(min_le_min_left _ hb').trans hb⟩

theorem local_maps [Fintype V] (hh : 1 ≤ h) (hq : 0 < q) (hd : 0 < δ) (hu : δ < 3)
    (hr : ∀ E ∈ H, E.card ≤ 2^h) (hm : 3 * δ * q * W.card < 2^l) :
    LocalMaps H W q δ (multiplier l h * q) 3 := by
  have hk : 0 < multiplier l h := by
    have ht : (0:ℝ) < stageCost l h := by exact_mod_cast hh.trans (count_low l h)
    unfold multiplier
    positivity
  let a := multiplier l h * q
  have ha : 0 < a := mul_pos hk hq
  refine from_sections ha hq.le (by norm_num : (0:ℝ) < 3) hu ?_ hr
  intro T B hsub _ hT hl
  have hB := subset_union_right.trans hsub
  let K := residual H T B
  have hK : ranked K B (2^h) := residual_ok hT hr
  rw [odds_one,Real.log_exp] at hl
  obtain ⟨G,hg,he⟩ := clipped (l:=l) hh hq ha le_rfl (H:=K) (W:=B) hK
  have hb : δ*q*B.card < (2:ℝ)^l/3 := by
    have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hB) :
      (B.card:ℝ) ≤ W.card) (show 0 ≤ δ*q by positivity)
    linarith
  have hp : min ((2:ℝ)^l/3) (bill q G) ≤ δ*q*B.card := by
    refine he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_)
    exact le_of_eq (by field_simp; unfold a; ring)
  exact ⟨G,hg,(min_le_iff.mp hp).resolve_left hb.not_ge⟩

end Decision
end
end Flagship.Containers.Routing

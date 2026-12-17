import HalfBudget
import ReachRoute

/-!
# The half-restriction hypothesis implies full-price tails and simultaneous maps
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


theorem price_bound (h : Step V r K) (hK : 0 < K) (hr : ranked H W r) (hq : 0 < q)
    (hp : 2048*K*q ≤ p) (hu : p ≤ 1) :
    p * τ q H ≤ 4*q*loss (odds p) H W := by
  have hp₀ : 0 < p := lt_of_lt_of_le (by positivity) hp
  obtain ⟨m,h₁,h₂⟩ := small_scale hp₀ hu
  obtain ⟨a,ha,hc⟩ := intensity (by positivity : 0 < (1/2:ℝ)^(m+1)) (by linarith)
  obtain ⟨n,hn,hn'⟩ := multiples ha (hc.trans_le h₁) hp₀ hu
  have hs := sampled h hK hr hq ha hc (by linarith)
  have hl := clean_loss ha.le hr.base
  have he := (Reach.amplify_loss (show 0 ≤ 2*a by positivity) hr.base n).trans
    (more_time hr.base (by positivity) hn)
  rw [start_loss hr.base (by positivity),start_loss hr.base hp₀.le] at he
  have hs' : 8 * chance a * τ q H ≤ 9*q*loss (odds (2*a)) H W :=
    hs.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  linarith [mul_le_mul_of_nonneg_right hn' (cost_nn hr.base hq.le),
    mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left he hq.le]

theorem tail (h : Step V r K) (hK : 0 < K)
    (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ r)
    (hq : 0 < q) (hp : 2048*K*q ≤ p) (hu : p ≤ 1) (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  by_cases he : ∅ ∈ H
  · have hz : okay H = fun _ => 0 := by
      funext X
      exact if_neg (fun hh => hh ∅ he (empty_subset _))
    simpa [hz,coin] using (Real.exp_pos (-(p*y/(4*q)))).le
  have hh : ranked H W r :=
    fun E ha => ⟨nonempty_iff_ne_empty.mpr (fun he' => he (he' ▸ ha)),hr E ha⟩
  have h₀ : 0 ≤ p := le_trans (by positivity) hp
  obtain ⟨G,hg,hc,_⟩ := optimal hh.base q
  have hf := hw G hg
  rw [hc] at hf
  apply (probability_bound h₀ hu hh.base).trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hf h₀).trans
    ((price_bound h hK hh hq hp hu).trans_eq (by ring)))

theorem density (h : Step V r K) (hK : 0 < K)
    (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ r)
    (hq : 0 < q) (hp : 2048*K*q ≤ p) (hu : p ≤ 1) (hw : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  refine (tail h hK hr hq hp hu hw).trans_eq ?_
  congr 2
  field_simp

theorem maps (h : Step V r K) (hK : 0 < K)
    (hr : ∀ E ∈ H, E.card ≤ r) (hq : 0 < q)
    (hd : 0 < δ) (hd' : δ ≤ 4) (W : Finset V) :
    Maps H W q δ (8192*K) := by
  let t := 2048*K*q
  rcases le_or_gt δ (4*t) with hu|hu
  · exact trivial_maps hq.le hd (by unfold t at hu;linarith) H W
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ 1 := by linarith
  have ho : 0 < odds t := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hyp : SmallGaps V r (odds t) q (δ/4) δ := by
    intro U A ha hl
    rw [odds_one,Real.log_exp] at hl
    have ha' : ranked A U r := ha
    obtain ⟨G,hg,hc,_⟩ := optimal ha'.base q
    refine ⟨G,hg,le_of_mul_le_mul_left ?_ ht⟩
    change t * bill q G ≤ t * (δ*q*U.card)
    rw [hc]
    exact (price_bound h hK ha' hq le_rfl ht').trans
      ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*q)).trans_eq (by ring))
  obtain ⟨f,g,hh⟩ := route ho hq.le hd.le (by linarith : δ/4 ≤ 1) hyp hr
    (disjoint_empty_left W) (b := t*W.card) (by simpa using Reach.initial ht.le H W)
  refine ⟨f,g,fun I hi hi' => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := hh I hi' (empty_subset _) (by simpa using hi)
  refine ⟨h₁,h₂,by simpa using h₃,(le_div_iff₀ hd).mpr ?_,h₅⟩
  unfold t at h₄
  linarith

end
end Flagship.Containers.Routing.Half

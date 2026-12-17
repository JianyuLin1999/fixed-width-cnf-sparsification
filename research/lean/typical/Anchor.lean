import ControlLimit

/-!
# Uniform control of near-clique prefixes

At length beta times the scale, every host-adapted subgraph with too few
p-cliques has at most an exponentially small fraction of near-cliques.
The normalization is deterministic. There is no hidden typicality input.
-/
namespace Typical.Extensions
open Finset Filter Induced Signal Face
open scoped Classical Topology
noncomputable section
variable {k p : ℕ} {α β γ B C A ε : ℝ}

def blocks (k p : ℕ) (β : ℝ) (n : ℕ) := cutoff k β n / p
def anchor (k p : ℕ) (β : ℝ) (n : ℕ) := p * blocks k p β n

theorem anchor_le (k p : ℕ) (β : ℝ) (n : ℕ) :
    anchor k p β n ≤ cutoff k β n := Nat.mul_div_le _ _

theorem anchor_lower (hk : 2 ≤ k) (hp : 0 < p) (h : α < β) :
    ∀ᶠ n in atTop, α * scale k n ≤ (anchor k p β n:ℝ) := by
  have ht := (scale_top hk).const_mul_atTop (sub_pos.mpr h)
  filter_upwards [ht.eventually_ge_atTop ((p:ℝ)+1)] with n hn
  have hh : (cutoff k β n:ℝ) ≤ (anchor k p β n:ℝ)+p := by
    have hh := Nat.lt_mul_div_succ (cutoff k β n) hp
    rw [Nat.mul_succ] at hh
    exact_mod_cast hh.le
  have hi : β * scale k n < (cutoff k β n:ℝ)+1 := Nat.lt_floor_add_one _
  change (p:ℝ)+1 ≤ (β-α)*scale k n at hn
  linarith

theorem anchor_add (hk : 2 ≤ k) (hb : 0 < β) (hg : β < γ) (p u : ℕ) :
    ∀ᶠ n in atTop, anchor k p β n+u ≤ cutoff k γ n := by
  filter_upwards [cutoff_add hk hb hg u] with n h
  exact (Nat.add_le_add_right (anchor_le k p β n) u).trans (Nat.le_floor h)

theorem root_slack (hp : 0 < p) (hB : 0 < B) (hβ : 0 < β) (h : B < C*β) :
    ∃ α C' s : ℝ, 0 < α ∧ α < β ∧ 0 < C' ∧ B < C'*α ∧ 0 < s ∧
      price C p + 2*s ≤ price C' p := by
  have hC : 0 < C := pos_of_mul_pos_left (hB.trans h) hβ.le
  obtain ⟨α,ha,ha'⟩ := exists_between ((div_lt_iff₀ hC).mpr (show B < β*C by linarith))
  have hα := (div_pos hB hC).trans ha
  obtain ⟨C',hc,hc'⟩ := exists_between ((div_lt_iff₀ hα).mpr (show B < C*α by
    linarith [(div_lt_iff₀ hC).mp ha]))
  have hl : price C p < price C' p := Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_right hc' (by positivity)))
  exact ⟨α,C',(price C' p-price C p)/2,hα,ha',(div_pos hB hα).trans hc,
    (div_lt_iff₀ hα).mp hc,by linarith,by linarith⟩

def Scarce (k p : ℕ) (A ε β B C : ℝ) (n : ℕ) (H : Graph n k) : Prop :=
  ∀ D : Graph n k, ¬ thick p C D →
    ((nearLayer H D (anchor k p β n) (limit A ε (scale k n))).card:ℝ) ≤
      price B (scale k n) * ideal n k 0 (anchor k p β n)

theorem scarce_whp (hk : 2 ≤ k) (hp : k ≤ p) (hA : 0 < A) (he : 0 < ε)
    (hβ : 0 < β) (hβ' : β < 1) (hB : 0 < B) (h : B < C*β) :
    WHP k (Scarce k p A ε β B C) := by
  have hpp : 0 < p := by omega
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hβ'
  obtain ⟨α,C',s,hα,hα',hC',hh,hs,hfee⟩ := root_slack hpp hB hβ h
  obtain ⟨σ,b,hσ,hb,hpay⟩ := payment_eventually hk hp hs
  let K := surcharge k b (slope A ε) α
  have hγ₀ := hβ.trans hγ
  have ht := (scale_top hk).const_mul_atTop (sub_pos.mpr hh)
  have hz := (scale_top hk).const_mul_atTop hα
  apply WHP.mono (control_whp hk hp hγ₀ hγ' hσ)
  filter_upwards [hpay,cumulative hk hγ₀ hγ' hs,anchor_add hk hβ hγ p p,
    anchor_lower hk hpp hα',ht.eventually_ge_atTop K,
    hz.eventually_ge_atTop ((2*k:ℕ):ℝ),(scale_top hk).eventually_gt_atTop 0]
    with n hpay' hu hq hl ht' hz' hr H c D hd
  have hj : 2*k ≤ p*blocks k p β n := Nat.cast_le.mp (hz'.trans hl)
  have hw (X : Point n) := weight_lower (X:=X) (H:=H) (D:=D) hk hp hb (slope_pos hA he).le hα hj hl
    (show (limit A ε (scale k n):ℝ) ≤ slope A ε * scale k n from
      Nat.floor_le (mul_pos (slope_pos hA he) hr).le)
  have hs' : price C p + s + (cutoff k γ n:ℝ)*jump (scale k n) ≤ price C' p := by
    linarith
  have he' : B*scale k n+K ≤ C'*(p*blocks k p β n:ℝ) := by
    have hh' := mul_le_mul_of_nonneg_left hl hC'.le
    unfold anchor at hh'
    rw [Nat.cast_mul] at hh'
    change K ≤ (C'*α-B)*scale k n at ht'
    linarith
  have hh' := c.near_bound (t:=blocks k p β n) hpay' hq (fun X hU => hw X hU) hs' he' hd
  rw [ideal,← mul_div_assoc,le_div_iff₀ (fact_pos _),mul_comm]
  exact hh'

end
end Typical.Extensions

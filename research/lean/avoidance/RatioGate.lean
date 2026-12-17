import RatioEarly

/-!
# Labels can be counted with a single optimizer at the output
-/
namespace Flagship.Containers.Routing.RatioBound
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def labelsAt (H : Graph V) (W Y : Finset V) (t p : ℝ) :=
  W.filter fun v => score H W t p (Y ∪ {v}) < (1/4:ℝ)*score H W t p Y

theorem blocked_bound (hp : 0 < p) (ht : 3*p/4 ≤ t) (hy : Legal H Y)
    (hq : 0 ≤ q) (he : ratio K W t (p/4) = value H W t (p/4) Y) :
    q*(blocked K W ∅).card ≤ 2*(q/p)*debt H W t p Y := by
  have h₀ : 0 < t := by linarith
  have h₁ : 0 ≤ p/4 := by positivity
  have hl := att_legal h₀.le h₁ hy he
  have hz := Z_pos h₁ hl W
  have hv := val_pos h₀.le h₁ hy W
  have hh := DualTime.pressure h₁ (by linarith : 0 ≤ t-p/4) K W ∅
  rw [add_sub_cancel] at hh
  have hm := (div_le_iff₀ hz).mpr hh
  rw [show Sprinkle.Z K W t ∅ / Sprinkle.Z K W (p/4) ∅ = _ from he] at hm
  have hd := Real.log_le_log hv hm
  rw [Real.log_exp] at hd
  have hy := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (blocked K W ∅).card)
  have hn : (blocked K W ∅).card * p ≤ 2 * debt H W t p Y := by
    unfold debt lossAt
    linarith
  rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hn hq]

theorem price_gate (hp : 0 < p) (ht : 3*p/4 ≤ t) (ht' : t ≤ p) (hu : p ≤ 1)
    (hy : Legal H Y) (hq : 0 ≤ q) (W : Finset V) :
    q*(labelsAt H W Y t p).card ≤ 2*(q/p)*debt H W t p Y := by
  obtain ⟨K,ha,he⟩ := attained H W Y t (p/4)
  have hs : labelsAt H W Y t p ⊆ blocked K W ∅ := by
    intro v hv
    obtain ⟨hw,hc⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hw,fun hl => hc.not_ge ?_⟩
    have hh := local_ratio hp ht ht' hu hy ha he (singleton_subset_iff.mpr hw) hl
    rw [card_singleton,pow_one] at hh
    exact hh
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) hq).trans
    (blocked_bound hp ht hy hq he)

theorem singleton (hp : 0 < p) (ht : 3*p/4 ≤ t) (hq : 0 ≤ q)
    (hr : ranked H W 1) :
    ∃ G, Covers G H ∧ bill q G ≤ 2*(q/p)*debt H W t p ∅ := by
  obtain ⟨K,ha,he⟩ := attained H W ∅ t (p/4)
  have hu : Guards K ∅ H := by
    intro X hx E he' hs
    exact ha E (hr _ he').2.1 (hx.mono (hs.trans subset_union_right)) E he' subset_union_right
  obtain ⟨hH,hb⟩ := Expansion.singleton hq hr hu
  refine ⟨H,hH,hb.trans ?_⟩
  exact blocked_bound hp ht hr.base.empty_ok hq he

end
end Flagship.Containers.Routing.RatioBound

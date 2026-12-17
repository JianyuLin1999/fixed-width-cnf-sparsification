import EnvelopeEarly

/-!
# Labels can be counted with a single optimizer at the output
-/
namespace Flagship.Containers.Routing.Envelope
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R d₀ : ℝ} {m k n r i h s l j d : ℕ} {v : V}

def labelsAt (H : Graph V) (W Y : Finset V) (t p : ℝ) :=
  W.filter fun v => score H W t p (Y ∪ {v}) ≤ (1/16:ℝ)*score H W t p Y

theorem price_gate (hp : 0 < p) (ht : p/2 ≤ t) (ht' : t ≤ 1)
    (hy : Legal H Y) (hq : 0 ≤ q) (W : Finset V) :
    q*(labelsAt H W Y t p).card ≤ 128*(q/p)*debt H W t p Y := by
  have h₀ : 0 < t := by linarith
  have h₁ : 0 ≤ p/8 := by positivity
  obtain ⟨K,ha,he⟩ := attained H W Y t (p/8)
  have hl := att_legal h₀.le h₁ hy he
  have hs : labelsAt H W Y t p ⊆ Heredity.gate K W ∅ t := by
    intro v hv
    obtain ⟨hw,hc⟩ := mem_filter.mp hv
    have hv' : ({v} : Finset V) ⊆ W := singleton_subset_iff.mpr hw
    have hu := Z_pos h₁ hl W
    have hz := Z_pos h₀.le hl W
    have he' := (div_eq_iff hu.ne').mp he
    refine mem_filter.mpr ⟨hw,?_⟩
    rw [empty_union]
    refine (section_bound h₁ h₀.le ha hv').trans
      ((mul_le_mul_of_nonneg_right hc hu.le).trans ?_)
    change 1/16 * value H W t (p/8) Y * _ ≤ _
    rw [mul_assoc,←he']
    linarith
  have hd := gap h₁ (by linarith : 2*(p/8) ≤ t) hl he
  have hh := D_nn h₀.le hl W
  have hx : q/t ≤ 2*(q/p) := by
    rw [mul_div_assoc',div_le_div_iff₀ h₀ hp]
    linarith [mul_le_mul_of_nonneg_left ht hq]
  calc
    _ ≤ (Heredity.gate K W ∅ t).card*q := by rw [mul_comm];gcongr
    _ ≤ _ := Heredity.gate_price h₀ ht' hl hq W
    _ ≤ 32*(2*(q/p))*(2*lossAt H W t (p/8) Y) :=
      mul_le_mul (by gcongr) hd hh (by positivity)
    _ = _ := by unfold debt;ring

theorem singleton (hp : 0 < p) (ht : p/2 ≤ t) (hq : 0 ≤ q)
    (hr : ranked H W 1) :
    ∃ G, Covers G H ∧ bill q G ≤ 3*(q/p)*debt H W t p ∅ := by
  obtain ⟨K,ha,he⟩ := attained H W ∅ t (p/8)
  have h₀ : 0 < t := by linarith
  have h₁ : 0 ≤ p/8 := by positivity
  have hl := att_legal h₀.le h₁ hr.base.empty_ok he
  have hu : Guards K ∅ H := by
    intro X hx E he' hs
    exact ha E (hr _ he').2.1 (hx.mono (hs.trans subset_union_right)) E he' subset_union_right
  obtain ⟨hH,hb⟩ := Expansion.singleton hq hr hu
  refine ⟨H,hH,hb.trans ?_⟩
  have hz := Z_pos h₁ hl W
  have hv := val_pos h₀.le h₁ hr.base.empty_ok W
  have hh := DualTime.pressure h₁ (by linarith : 0 ≤ t-p/8) K W ∅
  rw [add_sub_cancel] at hh
  have hm := (div_le_iff₀ hz).mpr hh
  rw [show Sprinkle.Z K W t ∅ / Sprinkle.Z K W (p/8) ∅ = _ from he] at hm
  have hd := Real.log_le_log hv hm
  rw [Real.log_exp] at hd
  have hy := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (blocked K W ∅).card)
  have hn : (blocked K W ∅).card * p ≤ 3 * debt H W t p ∅ := by
    unfold debt lossAt
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (blocked K W ∅).card) hp.le]
  rw [mul_div_assoc',div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hn hq]

end
end Flagship.Containers.Routing.Envelope

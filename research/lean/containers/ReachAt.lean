import ReachCut

/-!
# Price at one interval of intensities, regardless of rank
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}


namespace Reach



theorem at_time (hj : 10 ≤ j) (hn : Near H L) (hr : ranked H W r)
    (hr' : 1 ≤ r) (hl : min r (2^j) < 2^l)
    (hq : 0 < q) (ht : scale j l * q ≤ t) (ht' : t ≤ 1)
    (htb : t ≤ 2^j*q) (hv : 64*(L*t) ≤ 2^j) :
    ∃ G, Covers G H ∧ t * bill q G ≤ 4*q*D H W t ∅ := by
  let k := min r (2^j)
  have hk : 1 ≤ k := le_min hr' Nat.one_le_two_pow
  have hK : k ≤ 2^j := min_le_right _ _
  have hl' : 1 ≤ l := by
    by_contra! hh
    change k < 2^l at hl
    rw [show l = 0 by omega,pow_zero] at hl
    omega
  have hp := (mul_le_mul_of_nonneg_right (scale_min hj hl') hq.le).trans ht
  have ht₀ : 0 < t := by linarith
  let A := {E ∈ H | E.card ≤ 2^j}
  let B := {E ∈ H | 2^j < E.card}
  have ha : A ⊆ H := filter_subset _ _
  have hb : B ⊆ H := filter_subset _ _
  have hA : ranked A W k := fun E he =>
    ⟨(hr E (ha he)).1,(hr E (ha he)).2.1,le_min (hr E (ha he)).2.2 (mem_filter.mp he).2⟩
  have hB : ∀ E ∈ B, 2 ≤ E.card ∧ L*t ≤ E.card := by
    intro E he
    have he' : 2^j < E.card := (mem_filter.mp he).2
    have he'' : (2:ℝ)^j < E.card := by exact_mod_cast he'
    have hj' : 1 ≤ 2^j := Nat.one_le_two_pow
    exact ⟨by omega,by linarith [show (0:ℝ) ≤ L*t by positivity]⟩
  obtain ⟨G,hg,h₁⟩ := short hj (hn.down (fun E he => ⟨E,ha he,Subset.rfl⟩))
    hA hk hK hl hq ht ht' htb hv
  have h₂ := long_bill hp ht₀.le ht' hq.le hr hn hb hB
  refine ⟨G ∪ B,⟨?_,?_⟩,?_⟩
  · intro E he
    rcases le_or_gt E.card (2^j) with h|h
    · obtain ⟨F,hf,hs⟩ := hg.1 E (mem_filter.mpr ⟨he,h⟩)
      exact ⟨F,mem_union_left _ hf,hs⟩
    exact ⟨E,mem_union_right _ (mem_filter.mpr ⟨he,h⟩),Subset.rfl⟩
  · intro F hf
    rcases mem_union.mp hf with h|h
    · obtain ⟨hx,E,he,hs⟩ := hg.2 F h
      exact ⟨hx,E,ha he,hs⟩
    exact ⟨(hr F (hb h)).1,F,hb h,Subset.rfl⟩
  have hc : bill q (G ∪ B) ≤ bill q G + bill q B := subadd (fun _ => hq.le) _ _
  linarith [mul_le_mul_of_nonneg_left hc ht₀.le,
    mul_le_mul_of_nonneg_left (sub_loss ha ht₀.le hr.base) hq.le]

theorem amplify_loss (ht : 0 ≤ t) (hb : Based H W) (n : ℕ) :
    n * D H W t ∅ ≤ D H W (n*t) ∅ := by
  have hh : ∀ S, 0 ≤ okay H S := by intro S;unfold okay;split <;> norm_num
  have h := tensor_root ht hh (survival_anti H) W n
  have ha : Z H W (n*t) ∅ ≤ Z H W t ∅ ^ n := by
    simp only [Z,empty_union]
    refine le_trans (law_mono (by positivity) fun Y _ => ?_) h
    by_cases hy : Legal H Y
    · simp [okay,hy]
    simp only [okay,if_neg hy]
    positivity
  have he := Real.log_le_log (Z_pos (by positivity) hb.empty_ok W) ha
  rw [Real.log_pow] at he
  unfold D
  linarith


end Reach
end Sprinkle

end
end Flagship.Containers.Routing

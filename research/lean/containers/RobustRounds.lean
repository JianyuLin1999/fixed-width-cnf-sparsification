import RobustLedger

/-!
# Approaching some cheap-to-plant set within fewer than h deletions
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

def miss (H : Graph V) (h : ℕ) (X : Finset V) : ℝ := if Far H h X then 1 else 0

theorem miss_mono (H : Graph V) (h : ℕ) (X Y : Finset V) :
    miss H h (X ∪ Y) ≤ miss H h Y := by
  unfold miss
  split
  next hv => rw [if_pos (far_mono hv subset_union_right)]
  next => split <;> norm_num

theorem miss_step (H : Graph V) (h r : ℕ) (X Y : Finset V) :
    miss H h (X ∪ Y) ≤ miss (small H r X) h Y := by
  unfold miss
  split
  next hv => rw [if_pos (far_step hv r)]
  next => split <;> norm_num

theorem miss_zero (hw : ∀ E ∈ H, E ⊆ W ∧ E.card < h)
    (hh : Heavy q (remaining h 0) H) (X : Finset V) : miss H h X = 0 := by
  obtain ⟨E,he⟩ := hh.has (rem_zero _)
  exact if_neg fun hf =>
    (hw E he).2.not_ge ((hf E he).trans (card_le_card sdiff_subset))

theorem shortfall (hh : 0 < h) (hq : 0 ≤ q) (ha : 1024*q ≤ a)
    (m k : ℕ) (hw : ∀ E ∈ H, E ⊆ W ∧ E.card < h * 2^k)
    (ht : Heavy q (remaining h k) H) :
    law W (m*a) (miss H h) ≤ ceilingP h k m := by
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  induction m generalizing k H with
  | zero =>
    refine le_trans (b := law W ((0:ℕ)*a) (fun _ => 1)) ?_ (by
      rw [law_const]; exact begin_ceiling _ _)
    exact law_mono (by positivity) fun X _ => by unfold miss; split <;> norm_num
  | succ m ih =>
    have hm : 0 ≤ (m:ℝ)*a := by positivity
    cases k with
    | zero =>
      simp only [pow_zero,mul_one] at hw
      have he : miss H h = fun _ => 0 := funext (miss_zero hw ht)
      rw [he,law_const]
      exact (pos_ceiling _ _ _).le
    | succ k =>
      let r := h * 2^(k+1)-1
      have hpos : 0 < h * 2^(k+1) := by positivity
      have hs : r+1 = 2*(h*2^k) := by
        unfold r
        rw [Nat.sub_add_cancel hpos,pow_succ]
        ring
      have hr : ∀ E ∈ H, E.card ≤ r := fun E he => Nat.le_sub_one_of_lt (hw E he).2
      have hv : ∀ E ∈ H, E ⊆ W := fun E he => (hw E he).1
      let L := fun X => if fail H r q (toll h k) X then (1:ℝ) else 0
      have hL : law W a L ≤ (1/2:ℝ)^(h+1) :=
        (retry hr hv hs hq ha (toll_pos h k)).trans (pay_retry hh k)
      rw [Nat.cast_succ,show (m+1:ℝ)*a = a + m*a by ring, ←law_union]
      refine le_trans (b := law W a (fun X => ceilingP h k m + ceilingP h (k+1) m * L X))
        (law_mono ha' ?_) ?_
      · intro X _
        by_cases hi : Legal H X
        · by_cases hl : fail H r q (toll h k) X
          · dsimp only [L]
            rw [if_pos hl,mul_one]
            exact (law_mono hm (fun Y _ => miss_mono H h X Y)).trans
              ((ih _ hw ht).trans (le_add_of_nonneg_left (pos_ceiling _ _ _).le))
          · have hb : bill q (big H r X) ≤ toll h k := le_of_not_gt fun he => hl ⟨hi,he⟩
            rw [balance] at ht
            dsimp only [L]
            rw [if_neg hl,mul_zero,add_zero]
            exact (law_mono hm (fun Y _ => miss_step H h r X Y)).trans
              (ih _ (fun _ hf => rank_step hv hs X hf) (shrink hq hi ht hb))
        · have he : (fun Y => miss H h (X ∪ Y)) = fun _ => 0 :=
            funext fun Y => if_neg fun ht => hi (far_legal hh (far_mono ht subset_union_left))
          have hl : ¬fail H r q (toll h k) X := fun hf => hi hf.1
          dsimp only [L]
          rw [he,law_const,if_neg hl,mul_zero,add_zero]
          exact (pos_ceiling _ _ _).le
      · rw [law_plus,law_const]
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL (pos_ceiling _ _ _).le)).trans
          (add_retry hh k m)

end
end Flagship.Containers.Routing

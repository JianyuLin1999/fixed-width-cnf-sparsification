import ShortCost

/-!
# High-order differences are rare on almost all full samples
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a d : ℝ}

def tally (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ)
    (r s : ℕ) (B : Point n) :=
  ∑ X ∈ B.powersetCard s, ∑ C ∈ X.powersetCard r, flag (star H F h a X C)

theorem tally_nn (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ)
    (r s : ℕ) (B : Point n) : 0 ≤ tally H F h a r s B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nn _

theorem tally_avg (ha : Uniform A j) (hs : s ≤ j) (hr : r ≤ s) :
    avg A (tally H F h a r s) =
    (j.choose s:ℝ)*((s.choose r:ℝ)*law A s (stars H F h a r)) := by
  unfold law
  rw [← avg_mul,← avg_mul]
  refine avg_congr fun B hb => ?_
  have he : (0:ℝ) < j.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have he' : (0:ℝ) < s.choose r := Nat.cast_pos.mpr (Nat.choose_pos hr)
  rw [avg,card_powersetCard,ha B hb,mul_left_comm,
    mul_div_cancel₀ _ he.ne',mul_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [stars,avg,card_powersetCard,(mem_powersetCard.mp hx).2,mul_div_cancel₀ _ he'.ne']

theorem witness_tally (ht : h*u ≤ t) (B : Point n) :
    flag (¬Light H F h a B ∨ witness F h u B) ≤
      flag (¬Light H F h a B) + ∑ s ∈ Icc u t, tally H F h a (s-u) s B := by
  have hn : 0 ≤ ∑ s ∈ Icc u t, tally H F h a (s-u) s B :=
    sum_nonneg fun _ _ => tally_nn _ _ _ _ _ _ _
  by_cases hl : Light H F h a B
  · rw [flag_no (not_not.mpr hl),zero_add]
    by_cases hw : witness F h u B
    · obtain ⟨C,hc,hf,P,hp,hu,hs,hb⟩ := hw
      have hd := fan_disjoint hf hb
      let s := C.card+u
      have hx : C ∪ P ∈ B.powersetCard s :=
        mem_powersetCard.mpr ⟨union_subset hc hp,by rw [card_union_of_disjoint hd,hu]⟩
      have hy : C ∈ (C ∪ P).powersetCard (s-u) :=
        mem_powersetCard.mpr ⟨subset_union_left,by unfold s; omega⟩
      have hz : star H F h a (C ∪ P) C :=
        ⟨⟨hf,hl C hc hf⟩,by rw [union_sdiff_cancel_left hd]; exact hb⟩
      apply (flag_le _).trans
      apply le_trans _ (single_le_sum (f:=fun s => tally H F h a (s-u) s B)
        (fun _ _ => tally_nn _ _ _ _ _ _ _) (mem_Icc.mpr
          (show u ≤ s ∧ s ≤ t from ⟨by unfold s; omega,hs.trans ht⟩)))
      apply le_trans _ (single_le_sum
        (f:=fun X => ∑ D ∈ X.powersetCard (s-u), flag (star H F h a X D))
        (fun _ _ => sum_nonneg fun _ _ => flag_nn _) hx)
      exact (flag_yes hz).ge.trans (single_le_sum
        (f:=fun D => flag (star H F h a (C ∪ P) D)) (fun _ _ => flag_nn _) hy)
    rw [flag_no (not_or.mpr ⟨not_not.mpr hl,hw⟩)]
    exact hn
  rw [flag_yes hl]
  exact (flag_le _).trans (le_add_of_nonneg_right hn)

theorem witness_rare (hr : Ranked h F) (ha : Uniform A j)
    (ha' : 0 ≤ a) (ha'' : a ≤ 1/2) (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    avg A (fun B => flag (¬Light H F h a B ∨ witness F h u B)) ≤ 4*bill j t*d := by
  apply (avg_mono (fun B _ => witness_tally (H:=H) (F:=F) (a:=a) ht B)).trans
  rw [avg_add,avg_sum]
  have he (s) (hs : s ∈ Icc u t) :
      avg A (tally H F h a (s-u) s) ≤ (j.choose s:ℝ)*(4^s*(3*d)) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hs
    have hh := star_bound hr ha ha' ha'' hd hm
      (show s-u+u ≤ j by omega) (show s-u+u ≤ t by omega)
    rw [Nat.sub_add_cancel h₁] at hh
    rw [tally_avg ha (h₂.trans hj) (Nat.sub_le _ _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left (show law A s (stars H F h a (s-u)) ≤ 3*d by linarith)
      (Nat.cast_nonneg (s.choose (s-u))) |>.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.choose_le_two_pow s (s-u)).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)) (by positivity)
  apply (add_le_add hl (bill_pay (t:=t) (fun _ hs => (mem_Icc.mp hs).2) (by positivity) he)).trans
  linarith [mul_le_mul_of_nonneg_right (bill_one j t) hd]

end
end Typical.Survival

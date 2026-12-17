import CenterLaw

/-!
# Counting a common center that blocks every one of the sampled leaves
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a d : ℝ}

def star (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ) (X C : Point n) :=
  clean H F h a C ∧ Fan F C (X \ C)

def stars (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ) (r : ℕ) (X : Point n) :=
  avg (X.powersetCard r) fun C => flag (star H F h a X C)

def testStar (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ)
    (r : ℕ) (X Y : Point n) :=
  avg (X.powersetCard r) fun C => flag (star H F h a X C ∧ Y ⊆ C)

theorem star_next {v : Fin n} (hr : Ranked h F) (hc : C ⊆ X) (hv : v ∉ X) :
    flag (star H F h a (insert v X) C) ≤
      a * flag (star H F h a X C) + flag (star H F h a X C) * bias H F h C v := by
  by_cases hx : star H F h a X C
  · rw [flag_yes hx,mul_one,one_mul,bias]
    have hw : flag (star H F h a (insert v X) C) ≤ hits F h C v := by
      by_cases ht : star H F h a (insert v X) C
      · rw [flag_yes ht]
        exact hit_of_blocked hr hx.1.1 (ht.2 v
          (mem_sdiff.mpr ⟨mem_insert_self _ _,fun hh => hv (hc hh)⟩))
      rw [flag_no ht]
      exact hits_nn _ _ _ _
    linarith [hx.1.2]
  have ht : ¬star H F h a (insert v X) C := by
    intro hh
    exact hx ⟨hh.1,fun w hw => hh.2 w (sdiff_subset_sdiff (subset_insert _ _) Subset.rfl hw)⟩
  rw [flag_no ht,flag_no hx,mul_zero,zero_mul,add_zero]

theorem star_step (hr : Ranked h F) (ha : Uniform A j) (hi : i < j)
    (hr' : r ≤ i) (hm : Mixed H A h t d) (ht : i ≤ t) :
    law A (i+1) (stars H F h a r) ≤ a * law A i (stars H F h a r) + d := by
  let f := stars H F h a r
  let g := test H F h (testStar H F h a r)
  have hg : tip A i g ≤ d := by
    apply le_trans (le_abs_self _)
    apply le_trans _ (one_mul d).le
    apply hm i ht F _ _ zero_le_one
    intro X _ Y _
    rw [abs_of_nonneg (show 0 ≤ testStar H F h a r X Y from avg_nn fun _ _ => flag_nn _)]
    exact avg_le zero_le_one fun _ _ => flag_le _
  have hb : law A (i+1) f ≤ tip A i (fun X v => a * f X + g X v) := by
    rw [show f = (fun X => avg (X.powersetCard r) fun C => flag (star H F h a X C)) from rfl,
      center_last ha hi hr' (fun X C => flag (star H F h a X C))]
    apply tip_mono ha hi
    intro X _ v hv
    apply le_trans (avg_mono (K:=X.powersetCard r)
      (fun C hc => star_next (a:=a) (H:=H) hr (mem_powersetCard.mp hc).1 hv))
    rw [avg_add,avg_mul]
    simp_rw [bias_eq]
    rw [avg_row (star H F h a X) (fun Y => mark H F Y v)]
    exact le_rfl
  rw [tip_add,tip_mul,tip_before ha hi] at hb
  exact hb.trans (add_le_add_right hg _)

theorem star_bound (hr : Ranked h F) (ha : Uniform A j)
    (ha' : 0 ≤ a) (ha'' : a ≤ 1/2) (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : r+u ≤ j) (ht : r+u ≤ t) :
    law A (r+u) (stars H F h a r) ≤ a^u + 2*d := by
  induction u with
  | zero =>
    rw [pow_zero]
    exact le_trans (avg_le zero_le_one (fun _ _ => avg_le zero_le_one
      (fun _ _ => avg_le zero_le_one (fun _ _ => flag_le _)))) (by linarith)
  | succ u ih =>
    have h := star_step (a:=a) (r:=r) hr ha (show r+u < j by omega)
      (by omega) hm (by omega)
    apply h.trans
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (ih (by omega) (by omega)) ha',
      mul_le_mul_of_nonneg_right ha'' hd]

end
end Typical.Survival

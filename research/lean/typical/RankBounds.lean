import RankSamples

/-!
# Simultaneous bounds on the number of stored edge labels
-/
namespace Typical.Ranks
open Finset Extensions Signal Induced Blocks Packing Filter Links Face Trials Tables
open scoped Classical Topology
noncomputable section
variable {n : ℕ} {H : Graph n 2} {v w : Fin n} {h : ℝ}

theorem whp (hh : 0 < h) (hh' : h ≤ 1) : WHP 2 (Fit h) := by
  apply WHP.of_exponential (scale_top (le_refl 2))
  filter_upwards [poly_small (le_refl 2) (1024/h^2) 1,
    (scale_top (le_refl 2)).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n he hr hn
  apply (bounds hh hh' n).trans
  have hl : Real.log n ≤ scale 2 n := by
    rw [← graph_log hn]
    exact mul_le_of_le_one_left (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
  have ht : (2:ℝ) ≤ Real.exp (scale 2 n) := by linarith [Real.add_one_le_exp (scale 2 n)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
    (sq_nonneg (n:ℝ))).trans
  rw [show (n:ℝ)^2 = Real.exp (Real.log n + Real.log n) by
    rw [Real.exp_add,Real.exp_log (by positivity),sq],
    ← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he
  linarith only [hl,he]

def Good (h : ℝ) (n : ℕ) (H : Graph n 2) : Prop :=
  ∀ v w : Fin n, v ≤ w → n ≤ 4*v.val →
    Around (4*h) (avg v w ^ 2 / 2) ((edges n 2 (zone H v w)).card:ℝ)

theorem good (hh : 0 < h) (hh' : h ≤ 1/4) : WHP 2 (Good h) := by
  apply (whp hh (by linarith)).mono
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hh).eventually_ge_atTop 16]
    with n hn H hH v w hv hv'
  have ha := hH (v,w) (mem_filter.mpr ⟨mem_univ _,hv,hv'⟩)
  rw [edges_card]
  apply edge_around hh.le hh' (avg_pos _ _) _ ha
  linarith only [hn,mul_le_mul_of_nonneg_left (avg_lower hv' w) hh.le]

def item (H : Graph n 2) (v : Fin n) : Record n := ({v},zone H v v)

def block (H : Graph n 2) (v w : Fin n) : Descriptor n := (item H v,item H w)

theorem shared (H : Graph n 2) (h : v ≤ w) :
    zone H v v ∩ zone H w w = zone H v w := by
  unfold zone
  simp only [insert_eq_of_mem (mem_singleton_self _)]
  rw [show ({v,w} : Point n) = {v} ∪ {w} by simp,nexts_union]
  ext u
  simp only [mem_inter,mem_Iio]
  exact ⟨fun h' => ⟨h'.1.1,h'.1.2,h'.2.2⟩,fun h' =>
    ⟨⟨h'.1,h'.2.1⟩,h'.1.trans_le h,h'.2.2⟩⟩

theorem label_id (H : Graph n 2) (h : v ≤ w) :
    ((labels 2 (block H v w)).card:ℝ) + (edges n 2 (zone H v w)).card =
    ((edges n 2 (zone H v v)).card:ℝ) + (edges n 2 (zone H w w)).card := by
  rw [← shared H h,edge_inter,← Nat.cast_add,← Nat.cast_add]
  exact congrArg (fun x : ℕ => (x:ℝ)) (card_union_add_card_inter _ _)

theorem single_bound (hg : Good h n H) (hv : n ≤ 4*v.val) :
    ((labels 2 (block H v v)).card:ℝ) ≤ (1+4*h)*(v.val:ℝ)^2/8 := by
  have hh := (hg v v le_rfl hv).2
  rw [single_avg] at hh
  linarith only [hh,label_id H (le_refl v)]

theorem paired_bound (hp : 0 ≤ h) (hg : Good h n H) (hv : n ≤ 4*v.val) (hl : v < w) :
    ((labels 2 (block H v w)).card:ℝ) ≤
      (w.val:ℝ)^2/8 + 3*(v.val:ℝ)^2/32 + 2*h*(n:ℝ)^2 := by
  have hv' := (hg v v le_rfl hv).2
  have hw := (hg w w le_rfl (hv.trans (Nat.mul_le_mul_left _ (Fin.le_def.mp hl.le)))).2
  have hi := (hg v w hl.le hv).1
  rw [single_avg] at hv' hw
  rw [pair_avg hl] at hi
  have hh (a : Fin n) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg a.val)
    (Nat.cast_le.mpr a.isLt.le) 2) hp
  linarith only [hv',hw,hi,label_id H hl.le,hh v,hh w,mul_nonneg hp (sq_nonneg (n:ℝ))]

end
end Typical.Ranks

import Buckets

/-!
# A two-part cover at a positive integer exponent

A small family of unanchored masks covers the short solutions. Above
that length we only need one table per monochromatic anchor.
-/
namespace Typical.Buckets
open Finset Extensions Signal Induced Links Filter Blocks Profile Tables
open scoped Classical Topology
noncomputable section
variable {n q m j Q t M : ℕ} {H : Graph n 2} {u a ε γ : ℝ}

theorem short_cover (hd : Designed n j t M) (ht : t.choose 2 ≤ Q)
    (H : Graph n 2) {J : ℕ} (hJ : J ≤ j) : Solves H Q 0 J M := by
  obtain ⟨A,hA,hM,h⟩ := design hd.1 hd.2.1 hd.2.2
  let f := fun a => reply (∅,a) H
  refine ⟨A.image f,?_,card_image_le.trans hM,?_,?_⟩
  · intro W hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact one_mem _ _ _ (by rw [mem_masks.mp (hA ha)];exact ht)
  · intro Y hy
    obtain ⟨W,hw,hy⟩ := mem_biUnion.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    have hh : edges n 2 (Y \ ∅) ⊆ H := (mem_filter.mp hy).2.2
    rw [sdiff_empty] at hh
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  intro Y hy _ hY
  obtain ⟨a,ha,hya⟩ := h Y (hY.trans hJ)
  exact mem_biUnion.mpr ⟨f a,mem_image_of_mem f ha,accepts hy (by simpa using hya)⟩

theorem combined (hq : 0 < q) (hj : q*m < j) (hd : Designed n j t M)
    (hw : Width (m+1) t H) (ht : M + count n (m+1) q ≤ Q) :
    represents (dict n 2 (t.choose 2)) Q 0 (solutions (edges n 2) H) := by
  have h₁ := short_cover hd le_rfl H (show q*m+1 ≤ j from hj)
  have h₂ := long_cover hq hw (j:=n) le_rfl
  apply ((h₁.union h₂).more ht).represents
  have hem : tail n H = ∅ := by
    apply eq_empty_of_forall_notMem
    intro X hx
    have hs : X.card ≤ n := by simpa using card_le_univ X
    exact hs.not_gt (mem_filter.mp hx).2
  rw [hem,card_empty,Nat.cast_zero,zero_mul]

theorem short_parameters (m : ℕ) (he : 0 < ε) :
    ∃ u γ a : ℝ, Links.ratio (m+1) < u ∧ u^2 < Links.ratio (m+1)^2+ε/2 ∧
      1 < γ ∧ 0 < a ∧ a < (↑(m+1:ℕ):ℝ)*Real.log 2 ∧
      ∀ᶠ n in atTop, Designed n (cutoff 2 γ n) (maskSize u n) (copies a n) := by
  let α := (↑(m+1:ℕ):ℝ)*Real.log 2
  have hα : 0 < α := mul_pos (by positivity) Links.log2_pos
  obtain ⟨a,γ,v,u,ha,hg,hv,hu,hu',hc,hbit⟩ := slack 2 hα he
  have hlog := Real.log_neg hv (hu.trans hu')
  have h₁ := mul_lt_mul_of_neg_right hg hlog
  have ha' : 0 < a := by linarith
  have hr : Links.ratio (m+1) = Real.exp (-α) := by
    rw [Real.exp_neg,show α = _ from rfl,Real.exp_nat_mul,
      Real.exp_log (by norm_num),Links.ratio,one_div]
  have hl : Links.ratio (m+1) < v := by
    rw [hr]
    exact (Real.exp_lt_exp.mpr (show -α < Real.log v by linarith)).trans_eq (Real.exp_log hv)
  have hh : Real.exp (-(2:ℕ)*α) = Links.ratio (m+1)^2 := by
    rw [hr,sq,← Real.exp_add,Nat.cast_ofNat]
    congr 1
    ring
  rw [hh] at hbit
  refine ⟨u,γ,a,hl.trans hu,hbit,hg,ha',ha,?_⟩
  have hp := design_power (u:=1) one_pos hv hu hu' (show 0 < γ by linarith) hc
  have hf (n : ℕ) : maskSize 1 n = n := by simp [maskSize]
  simpa only [one_mul,hf] using hp

def groups (m n : ℕ) := cutoff 2 1 n / m

theorem enough_groups (hm : 1 ≤ m) (hg : 1 < γ) :
    ∀ᶠ n in atTop, 0 < groups m n ∧ groups m n*m < cutoff 2 γ n := by
  filter_upwards [(scale_top (le_refl 2)).eventually_ge_atTop (m:ℝ),
    cutoff_add (le_refl 2) (by norm_num : (0:ℝ)<1) hg 1] with n hn hr
  have hu : m ≤ cutoff 2 1 n := Nat.le_floor (by simpa using hn)
  exact ⟨Nat.div_pos hu hm,(Nat.lt_succ_of_le (Nat.div_mul_le_self _ _)).trans_le
    (Nat.le_floor hr)⟩

end
end Typical.Buckets

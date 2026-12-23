import WalkBoundaryCost

/-!
# The critical coefficient lies in an interval of length one
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real Filter Topology
variable {M R : ℕ → ℕ}

namespace Gates

theorem fraction_limit (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => (labels (log (M n)):ℝ)/(labels (log (M n))+2:ℝ)) atTop (𝓝 1) := by
  have ht := tendsto_log_atTop.comp (mlimit hm)
  have hk : Tendsto (fun n => (labels (log (M n)):ℝ)+2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ht
    filter_upwards [size_conditions hm] with n hn
    have hl := (labels_bound hn.1).2.1
    simp only [Function.comp_apply]
    nlinarith only [hl,sq_nonneg (log (M n)-1/2)]
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (hk.const_div_atTop 2)
  rw [sub_zero] at hh
  exact hh.congr fun n => by field_simp;ring

theorem expense_limit (hm : Tendsto M atTop atTop)
    (hc : 0 < c) (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c)) :
    Tendsto (fun n => expense (M n) (R n)) atTop (𝓝 (1 + reserve c)) := by
  have hl := (fraction_limit hm).mul h
  rw [one_mul] at hl
  exact (reserve_continuous hc hl).const_add 1

end Gates

theorem upper_rate (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hc : 0 < c) (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c))
    (hb : 1+reserve c < b) :
    ∀ᶠ n in atTop, log (M n)*threshold (M n) (R n) < b := by
  have hd : Tendsto (fun n => gap (M n) (R n)) atTop (𝓝 (-log c)) := by
    refine (h.log hc.ne').neg.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    rw [vacancy,←vacancies _ hn,log_exp,neg_neg]
  have hl := hd.div_atTop (tendsto_log_atTop.comp (mlimit hm))
  have hu := Gates.budget_limit (D:=fun n => Gates.expense (M n) (R n)) hm (c:=1+reserve c)
    (tendsto_const_nhds (x:=(1:ℝ))) (by simpa using Gates.expense_limit hm hc h)
  simp only [mul_one] at hu
  filter_upwards [central hm (R:=R) (c:=max 0 0)
    (hl.max (tendsto_const_nhds (x:=(0:ℝ)))),Gates.holds hm hr,
    hu.eventually_lt_const hb] with n hg hh hn
  exact (hh hg).1.trans_lt hn

theorem critical_interval (hm : Tendsto M atTop atTop) (hr : Tendsto R atTop atTop)
    (hc : 0 < c) (h : Tendsto (fun n => vacancy (M n) (R n)) atTop (𝓝 c))
    (ha : a < reserve c) (hb : 1+reserve c < b) :
    ∀ᶠ n in atTop, a < log (M n)*threshold (M n) (R n) ∧
      log (M n)*threshold (M n) (R n) < b :=
  (lower_rate hm hr hc h ha).and (upper_rate hm hr hc h hb)

end
end Flagship.Containers.Routing.Half.Walk

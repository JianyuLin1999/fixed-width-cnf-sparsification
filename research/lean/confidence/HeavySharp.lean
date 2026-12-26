import HeavyBound
import PeakBoxes

/-!
# Exact attainment at every integral budget
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}


omit [DecidableEq V] in
theorem edge_formula (E : Finset V) (w : V → ℝ) (t : ℝ) :
    survive {E} E w t = 1 - ∏ v ∈ E, (1-exp (-(t*w v))) := by
  classical
  have h : 1 - survive {E} E w t = ∏ v ∈ E, (1-exp (-(t*w v))) := by
    rw [complement,mean,sum_eq_single_of_mem E (mem_powerset.mpr Subset.rfl)]
    · have hn : ¬Legal ({E} : Graph V) E :=
        fun h => h E (mem_singleton_self E) Subset.rfl
      rw [okay,if_neg hn,sub_zero,mul_one,mul_sum,←sum_neg_distrib,exp_sum,
        Profile.line,←prod_mul_distrib]
      apply prod_congr rfl
      intro v _
      rw [odds,mul_sub,←exp_add,neg_add_cancel,exp_zero,mul_one]
    intro X hx hne
    have hl : Legal ({E} : Graph V) X := by
      intro F hf hs
      rw [mem_singleton.mp hf] at hs
      exact hne (Subset.antisymm (mem_powerset.mp hx) hs)
    simp [okay,hl]
  linarith only [h]

omit [DecidableEq V] in
theorem edge (E : Finset V) (t : ℝ) :
    survive {E} E (fun _ => 1) t = miss t E.card := by
  simp only [edge_formula,mul_one,prod_const,miss]

omit [DecidableEq V] in
theorem edge_costly (E : Finset V) : Costly {E} (fun _ => 1) 1 := by
  classical
  intro G hg
  obtain ⟨F,hf,_⟩ := hg.1 E (mem_singleton_self E)
  have h := card_pos.mpr (show G.Nonempty from ⟨F,hf⟩)
  simp only [Fragments.price,prod_const_one,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 1 ≤ G.card from h)

/-- A matching of `n` unit-weight edges of size `r` attains the bound
simultaneously at every time. Its own edge cover costs exactly `n`. -/
theorem attain (hr : 1 ≤ r) (n : ℕ) :
    ∃ (W : Finset ℕ) (H : Graph ℕ), ranked H W r ∧ H.card = n ∧
      Costly H (fun _ => 1) n ∧
      ∀ t : ℝ, survive H W (fun _ => 1) t = miss t r ^ n := by
  induction n with
  | zero =>
    refine ⟨∅,∅,by simp [ranked],rfl,?_,?_⟩
    · simpa only [Nat.cast_zero] using
        (zero_cost (w:=fun _ : ℕ => 1) (fun _ => zero_lt_one) ∅)
    intro t
    simp [survive,mean,Profile.line,okay,Legal]
  | succ n ih =>
    obtain ⟨W,H,hH,hcard,hc,ht⟩ := ih
    obtain ⟨E,hd,he⟩ := fresh W r
    have hn := card_pos.mp (show 0 < E.card by omega)
    have hE : ranked {E} E r := by
      intro F hf
      rw [mem_singleton.mp hf]
      exact ⟨hn,Subset.rfl,he.le⟩
    have hne : E ∉ H := by
      obtain ⟨i,hi⟩ := hn
      exact fun h => disjoint_left.mp hd ((hH E h).2.1 hi) hi
    refine ⟨W ∪ E,H ∪ {E},disjoint_rank hH hE,?_,?_,?_⟩
    · rw [union_comm,singleton_union,card_insert_of_notMem hne,hcard]
    · rw [Nat.cast_succ]
      exact disjoint_cost hH.base hE.base hd hc (edge_costly E) (fun _ => zero_lt_one)
    intro t
    rw [disjoint_law hH.base hE.base hd,edge,ht,he,pow_succ]

theorem integer_max (hr : 1 ≤ r) (ht : 0 ≤ t) (n : ℕ) :
    IsGreatest {z : ℝ | ∃ (W : Finset ℕ) (H : Graph ℕ) (w : ℕ → ℝ),
      ranked H W r ∧ (∀ v, 1 ≤ w v) ∧ Costly H w n ∧ z = survive H W w t}
      ((1-(1-exp (-t))^r)^n) := by
  constructor
  · obtain ⟨W,H,hH,_,hc,h⟩ := attain hr n
    exact ⟨W,H,fun _ => 1,hH,fun _ => le_rfl,hc,(h t).symm⟩
  rintro z ⟨W,H,w,hH,hw,hc,rfl⟩
  simpa only [Real.rpow_natCast] using weighted hr ht hH hw hc

end
end Flagship.Containers.Routing.Precision.Heavy

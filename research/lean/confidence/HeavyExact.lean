import HeavySharp
import HeavySmall

/-!
# Extremizers with one unrestricted weight per edge

For a positive fractional budget at most one, one edge with a single
weight equal to the budget attains the upper bound. Integral budgets are
attained by the same unit-weight matchings as in the all-heavy case.
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}

def attainable (r : ℕ) (t T : ℝ) : Set ℝ :=
  {z | ∃ (W : Finset ℕ) (H : Graph ℕ) (w : ℕ → ℝ), ranked H W r ∧
    (∀ v, 0 < w v) ∧ (∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 1) ∧
    Costly H w T ∧ z = survive H W w t}

theorem integer_exact (hr : 1 ≤ r) (ht : 0 ≤ t) (n : ℕ) :
    IsGreatest (attainable r t n) ((1-(1-exp (-t))^r)^n) := by
  constructor
  · obtain ⟨W,H,hH,_,hc,h⟩ := attain hr n
    exact ⟨W,H,fun _ => 1,hH,fun _ => zero_lt_one,by simp,hc,(h t).symm⟩
  rintro z ⟨W,H,w,hH,hw,hl,hc,rfl⟩
  simpa only [Real.rpow_natCast] using mixed hr ht hH hw hl hc

theorem fractional_attain (hT : 0 < T) (hu : T ≤ 1) (t : ℝ) (k : ℕ) :
    1 - (1-exp (-(t*T)))*(1-exp (-t))^k ∈ attainable (k+1) t T := by
  obtain ⟨A,hd,ha⟩ := fresh {0} k
  have hn : 0 ∉ A := disjoint_singleton_left.mp hd
  let E := insert 0 A
  let w (v : ℕ) := if v = 0 then T else 1
  have hw (v) : 0 < w v := by unfold w; split <;> positivity
  have hi (v) (hv : v ≠ 0) : w v = 1 := by simp [w,hv]
  have hl (v) (hv : w v < 1) : v = 0 := by
    by_contra h
    exact (hi v h).not_lt hv
  refine ⟨E,{E},w,?_,hw,?_,?_,?_⟩
  · intro F hf
    rw [mem_singleton.mp hf]
    refine ⟨insert_nonempty _ _,Subset.rfl,?_⟩
    unfold E
    rw [card_insert_of_notMem hn,ha]
  · intro F _
    exact card_le_one.mpr fun i h j h' =>
      (hl i (mem_filter.mp h).2).trans (hl j (mem_filter.mp h').2).symm
  · intro G hg
    obtain ⟨F,hf,_⟩ := hg.1 E (mem_singleton_self E)
    refine le_trans ?_ (single_le_sum (f:=fun F => ∏ v ∈ F, w v)
      (fun _ _ => prod_nonneg (fun v _ => (hw v).le)) hf)
    by_cases h : 0 ∈ F
    · rw [prod_eq_single_of_mem 0 h (fun v _ hv => hi v hv)]
      simp [w]
    rw [prod_eq_one (fun v hv => hi v (by rintro rfl; contradiction))]
    exact hu
  rw [edge_formula]
  unfold E
  rw [prod_insert hn,show w 0 = T by simp [w]]
  have hp : (∏ v ∈ A, (1-exp (-(t*w v)))) = (1-exp (-t))^k := by
    rw [←ha,←prod_const]
    apply prod_congr rfl
    intro v hv
    rw [hi v (by rintro rfl; contradiction),mul_one]
  rw [hp]

theorem fractional_exact (ht : 0 ≤ t) (hT : 0 ≤ T) (hu : T ≤ 1) (k : ℕ) :
    IsGreatest (attainable (k+1) t T) (1 - (1-exp (-(t*T)))*(1-exp (-t))^k) := by
  rcases hT.eq_or_lt with h|h
  · subst T
    simpa using integer_exact (Nat.succ_pos k) ht 0
  refine ⟨fractional_attain h hu t k,?_⟩
  rintro z ⟨W,H,w,hH,hw,hl,hc,rfl⟩
  exact small ht hu hH hw hl hc

end
end Flagship.Containers.Routing.Precision.Heavy

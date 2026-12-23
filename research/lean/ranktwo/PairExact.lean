import PairLimit

/-!
# Exact integer-price suprema in ordinary bipartite sampling
-/
namespace Flagship.Containers.Routing.Pair
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {L R A B W : Finset V}
variable {w : V → ℝ} {t T : ℝ}
variable {U : Finset V} {G : Graph V} {p q x δ : ℝ} {n m j : ℕ}
open Precision Profile Real
open scoped FinsetFamily

theorem universal (T t : ℝ) (strict : Bool) :
    ∀ y ∈ values T t strict, y ≤ exp (-(rateCurve 2 t * T)) := by
  rintro _ ⟨W,H,p,q,hq,hp,hp',rfl,h,hc,_,rfl⟩
  exact sampling h hq hp hp' hc

theorem bracket (ht : 0 < t) (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) (strict : Bool) :
    testCurve m x t ≤ sSup (values (m+x) t strict) ∧
      sSup (values (m+x) t strict) ≤ exp (-(rateCurve 2 t * (m+x))) := by
  have hb : BddAbove (values (m+x) t strict) := ⟨_,universal _ _ _⟩
  obtain ⟨y,hy,_⟩ := sampled_boxes ht zero_lt_one hx hu m strict
  refine ⟨?_,csSup_le ⟨y,hy⟩ (universal _ _ _)⟩
  let f (δ : ℝ) :=
    (1-(chance (t+δ))^2)^m * (1-chance (t*x+δ)*chance (t+δ))
  have he : Continuous f := by unfold f chance; fun_prop
  have := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have h : f 0 ≤ sSup (values (m+x) t strict) := by
    refine le_of_tendsto (he.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨a,ha,hl⟩ := sampled_boxes ht hδ hx hu m strict
    exact hl.trans (le_csSup hb ha)
  simpa only [f,testCurve,add_zero] using h

/-- For each time the answer is the same for the strict and weak price cuts.
The supremum includes an arbitrary common positive vertex price q. -/
theorem integer (ht : 0 < t) (m : ℕ) (strict : Bool) :
    sSup (values m t strict) = (1 - (1-exp (-t))^2)^m := by
  obtain ⟨hl,hu⟩ := bracket ht le_rfl zero_lt_one m strict
  rw [add_zero] at hl hu
  apply le_antisymm
  · apply hu.trans_eq
    rw [←neg_mul, mul_comm, Real.exp_nat_mul,
      rateCurve,neg_neg,Real.exp_log (rate_domain (by decide) ht.le)]
    rfl
  simpa [testCurve,chance] using hl

end
end Flagship.Containers.Routing.Pair

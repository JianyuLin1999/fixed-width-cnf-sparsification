import EdgeWeighted
import PairExact
import PairSixLaw

/-!
# Exact integer-price suprema for all graphs under ordinary sampling
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

theorem pair_curve (ht : 0 ≤ t) :
    exp (-(t-rebate t)) = 1 - (1-exp (-t))^2 := by
  rw [neg_sub,sub_eq_add_neg,exp_add,rebate_exp ht]
  ring

theorem sampling (hr : ranked H W 2) (hq : 0 < q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : ∀ G, Covers G H → T ≤ ∑ F ∈ G, q^F.card) :
    coin W p (okay H) ≤ exp (-((p/q-rebate (p/q))*T)) := by
  refine (ordinary hq hp hp' H W).trans (weighted hr (fun _ => hq) (div_nonneg hp hq.le) ?_)
  apply lower (fun _ => hq)
  simpa only [Fragments.price,prod_const]

theorem contains (T t : ℝ) (strict : Bool) :
    Pair.values T t strict ⊆ outcomes 2 T t strict := by
  rintro _ ⟨U,G,p,q,hq,hp,hp',he,hb,hc,hs,rfl⟩
  refine ⟨U,G,p,q,hq,hp,hp',he,?_,?_,?_,rfl⟩
  · intro E hE
    refine ⟨(hb.base E hE).1,(hb.base E hE).2,?_⟩
    obtain ⟨L,R,_,h⟩ := hb
    obtain ⟨i,hi,j,hj,rfl⟩ := h.2 E hE
    exact (card_pair (show i ≠ j by rintro rfl; exact disjoint_left.mp h.1 hi hj)).le
  · intro K hK
    simpa only [Fragments.price,prod_const] using hc K (to_hits hK)
  intro h K hK
  simpa only [Fragments.price,prod_const] using hs h K (to_hits hK)

theorem compare (ht : 0 < t) (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) (strict : Bool) :
    sSup (Pair.values (m+x) t strict) ≤ worst 2 (m+x) t strict := by
  obtain ⟨y,hy,_⟩ := Pair.sampled_boxes ht zero_lt_one hx hu m strict
  exact csSup_le_csSup (bounded _ _ _ _) ⟨y,hy⟩ (contains _ _ _)

theorem interval (ht : 0 < t) (hx : 0 ≤ x) (hu : x < 1) (m : ℕ) (strict : Bool) :
    Pair.testCurve m x t ≤ worst 2 (m+x) t strict ∧
      worst 2 (m+x) t strict ≤ exp (-((t-rebate t)*(m+x))) := by
  obtain ⟨y,hy,_⟩ := box_construction ht zero_lt_one hx hu 1 m strict
  refine ⟨(Pair.bracket ht hx hu m strict).1.trans (compare ht hx hu m strict),csSup_le ⟨y,hy⟩ ?_⟩
  rintro _ ⟨U,G,p,q,hq,hp,hp',rfl,hr,hc,_,rfl⟩
  exact sampling hr hq hp hp' hc

/-- The same exact value holds for the weak and strict price conditions. -/
theorem integer (ht : 0 < t) (m : ℕ) (strict : Bool) :
    worst 2 m t strict = (1-(1-exp (-t))^2)^m := by
  obtain ⟨hl,hu⟩ := interval ht le_rfl zero_lt_one m strict
  rw [add_zero] at hl hu
  apply le_antisymm
  · apply hu.trans_eq
    rw [←neg_mul,mul_comm,Real.exp_nat_mul,pair_curve ht.le]
  simpa [Pair.testCurve,chance] using hl

theorem half_extra (ht : 0 < t) (strict : Bool) :
    Pair.testCurve 1 (1/2) t < worst 2 (3/2) t strict := by
  have h := compare ht (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) 1 strict
  norm_num at h
  exact (Pair.Six.improves ht strict).trans_le h

end
end Flagship.Containers.Routing.Precision.Dyad.Exact

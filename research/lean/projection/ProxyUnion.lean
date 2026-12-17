import DoubleAvoid

/-!
# Pricing the overlap of two completions

The loss for a collision of proxy sets is at most exp(q m) per label.
No independence of the labels within a local string is required.
-/
namespace Robust
open Finset
open scoped Classical
noncomputable section
variable {E X Y L R : Type} [DecidableEq E]
  {P : Side X L} {Q : Side Y R} {f : X → Y → Finset E}
  {q m a : ℝ} {x : X} {y z : Y}

def Links (P : Side X L) (Q : Side Y R) (f : X → Y → Finset E) : Prop :=
  ∀ x ∈ P.base, ∀ y ∈ Q.base, ∀ z ∈ Q.base,
    ((P.proxy x).card:ℝ)*(Q.proxy y ∪ Q.proxy z).card ≤ (f x y ∪ f x z).card

def joinLabels (P : Side X L) (Q : Side Y R) (x : X) (y : Y) : Matrix L R :=
  P.label x ×ˢ Q.label y

def survival (q m : ℝ) := Real.exp (-q*m^2)

theorem direct (hp : P.Base m) (hq : Q.Base m) : Links P Q (joinLabels P Q) := by
  intro x hx y hy z hz
  have h : (P.proxy x) ×ˢ (Q.proxy y ∪ Q.proxy z) ⊆
      joinLabels P Q x y ∪ joinLabels P Q x z := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_product.mp he
    rcases mem_union.mp hb with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨hp.sub x hx ha,hq.sub y hy h⟩)
    exact mem_union_right _ (mem_product.mpr ⟨hp.sub x hx ha,hq.sub z hz h⟩)
  have hu := card_le_card h
  rw [card_product] at hu
  exact_mod_cast hu

theorem reverse (hp : P.Base m) (hq : Q.Base m) :
    Links Q P (fun y x => joinLabels P Q x y) := by
  intro y hy x hx z hz
  have h : (P.proxy x ∪ P.proxy z) ×ˢ Q.proxy y ⊆
      joinLabels P Q x y ∪ joinLabels P Q z y := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_product.mp he
    rcases mem_union.mp ha with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨hp.sub x hx h,hq.sub y hy hb⟩)
    exact mem_union_right _ (mem_product.mpr ⟨hp.sub z hz h,hq.sub y hy hb⟩)
  have hu := card_le_card h
  rw [card_product,Nat.mul_comm] at hu
  exact_mod_cast hu

theorem overlap (hp : P.Base m) (hq : Q.Base m) (hl : Links P Q f)
    (hx : x ∈ P.base) (hy : y ∈ Q.base) (hz : z ∈ Q.base) :
    2*m^2 - 2*m*(m-(P.proxy x).card) -
      m*(m-(Q.proxy y).card) - m*(m-(Q.proxy z).card) -
      m*hits (Q.proxy y) (Q.proxy z) ≤ (f x y ∪ f x z).card := by
  have hu : ((Q.proxy y ∪ Q.proxy z).card:ℝ) + hits (Q.proxy y) (Q.proxy z) =
      (Q.proxy y).card+(Q.proxy z).card := by
    unfold hits
    exact_mod_cast card_union_add_card_inter (Q.proxy y) (Q.proxy z)
  have hb : ((Q.proxy y ∪ Q.proxy z).card:ℝ) ≤ 2*m := by
    linarith only [hu,hits_nn (Q.proxy y) (Q.proxy z),hq.cap _ hy,hq.cap _ hz]
  apply le_trans _ (hl x hx y hy z hz)
  linarith only [mul_nonneg (sub_nonneg.mpr (hp.cap _ hx)) (sub_nonneg.mpr hb),
    congrArg (fun t => m*t) hu]

theorem probability_bound (hp : P.Base m) (hq : Q.Base m) (hl : Links P Q f)
    (h : 0 ≤ q) (hx : x ∈ P.base) (hy : y ∈ Q.base) (hz : z ∈ Q.base) :
    Real.exp (-q*(f x y ∪ f x z).card) ≤
      (survival q m)^2 * (P.weight q m x)^2 * Q.matchWeight q m y z * Q.weight q m z := by
  rw [survival,Side.matchWeight,Side.weight,Side.weight,Side.weight,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left (overlap hp hq hl hx hy hz) h]

end
end Robust

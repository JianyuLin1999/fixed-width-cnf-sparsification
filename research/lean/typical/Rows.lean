import JointTrials
import Balance

/-!
# Simultaneous local tests
-/
namespace Typical.Signal
open Finset Filter
open scoped Classical
noncomputable section
variable {n k : ℕ} {I : Type*}

@[simp] theorem mem_fails {H : Graph n k} {P : Graph n k → Prop} :
    H ∈ fails P ↔ ¬ P H := by simp [fails]

theorem all_tests (A : Finset I) (P : I → Graph n k → Prop)
    {u : ℝ} (h : ∀ i ∈ A, prob (fails (P i)) ≤ u) :
    prob (fails (fun H => ∀ i ∈ A, P i H)) ≤ (A.card:ℝ) * u := by
  have hs : fails (fun H => ∀ i ∈ A, P i H) ⊆ A.biUnion fun i => fails (P i) := by
    intro H hH
    have hp : ¬ ∀ i ∈ A, P i H := mem_fails.mp hH
    obtain ⟨i,hi⟩ := not_forall.mp hp
    obtain ⟨hm,hb⟩ := Classical.not_imp.mp hi
    exact mem_biUnion.mpr ⟨i,hm,mem_fails.mpr hb⟩
  refine (prob_mono hs).trans ((Trials.prob_biUnion _ _).trans ?_)
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

end
end Typical.Signal

namespace Typical.Extensions
open Finset Blocks Induced Trials Signal
open scoped Classical
noncomputable section
variable {n k i b Q : ℕ} {X Y : Point n} {H : Graph n k} {h : ℝ}

def pairs (n Q : ℕ) :=
  ((range (Q+1)).biUnion fun b => sets n b ×ˢ sets n b).filter fun z =>
    z.1.card ≤ (z.1 ∩ z.2).card + 1

theorem to_pairs (hs : Shape i b X Y) (hq : b ≤ Q) : (X,Y) ∈ pairs n Q := by
  refine mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨b,mem_range.mpr (by omega),mem_product.mpr ⟨mem_sets.mpr hs.left,mem_sets.mpr hs.right⟩⟩,?_⟩
  simpa only [hs.left,hs.overlap] using hs.gap

theorem of_pairs (hz : (X,Y) ∈ pairs n Q) :
    Shape (X ∩ Y).card X.card X Y ∧ X.card ≤ Q := by
  obtain ⟨hu,hi⟩ := mem_filter.mp hz
  obtain ⟨b,hb,hm⟩ := mem_biUnion.mp hu
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  have hx' := mem_sets.mp hx
  exact ⟨⟨rfl,(mem_sets.mp hy).trans hx'.symm,rfl,hi⟩,hx'.le.trans
    (Nat.le_of_lt_succ (mem_range.mp hb))⟩

theorem pairs_card (hn : 0 < n) (Q : ℕ) :
    (pairs n Q).card ≤ (Q+1) * n^(2*Q) := by
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  simp only [card_product,card_sets]
  have hh (b : ℕ) (hb : b ∈ range (Q+1)) : n.choose b * n.choose b ≤ n^(2*Q) := by
    have he := (Nat.choose_le_pow n b).trans
      (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hb)))
    rw [mul_comm 2 Q,pow_mul,sq]
    exact Nat.mul_le_mul he he
  simpa using sum_le_card_nsmul _ _ _ hh

def Rows (H : Graph n k) (Q : ℕ) (h : ℝ) : Prop :=
  ∀ z ∈ pairs n Q, Fits h z.1 z.2 H

theorem Rows.fit (hr : Rows H Q h) (hs : Shape i b X Y) (hb : b ≤ Q) :
    Around h (mean n k i b) (both H X Y).card := by
  have ha := hr (X,Y) (to_pairs hs hb)
  change Around h (mean n k (X ∩ Y).card X.card) (both H X Y).card at ha
  rwa [hs.overlap,hs.left] at ha

theorem Rows.single (hr : Rows H Q h) (hx : X.card ≤ Q) :
    Around h (loss n k X.card) (nexts H X).card := by
  have ha := hr.fit (Shape.self X) hx
  rwa [mean_self,both_self] at ha

theorem rows_bound (hk : 2 ≤ k) (hn : 0 < n) (hh : 0 < h)
    (hh' : h ≤ 1) (hQ : 4*(Q:ℝ) ≤ h*n) :
    prob (fails (fun H : Graph n k => Rows H Q h)) ≤
      (((Q:ℝ)+1) * (n:ℝ)^(2*Q)) * (2 * Real.exp (-(h^2*loss n k (Q+1))/16)) := by
  have hb (z : Point n × Point n) (hz : z ∈ pairs n Q) :
      prob (fails (Fits h z.1 z.2 : Graph n k → Prop)) ≤
        2 * Real.exp (-(h^2 * loss n k (Q+1))/16) :=
    one_row hk (of_pairs hz).1 (of_pairs hz).2 hh hh' hQ
  refine (all_tests (pairs n Q) (fun z => Fits h z.1 z.2) hb).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pairs_card hn Q) (by positivity)

end
end Typical.Extensions

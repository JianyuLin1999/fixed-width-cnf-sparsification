import BoxCredit

/-!
# Deterministic rounding of independently activated library choices
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype I] [DecidableEq I] [DecidableEq X]

namespace Law

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
theorem choose (μ : Law X) (f : X → ℝ) : ∃ x, 0 < μ.mass x ∧ μ.E f ≤ f x := by
  let S := univ.filter fun x => 0 < μ.mass x
  have hn : S.Nonempty := by
    by_contra h
    have he : ∀ x, μ.mass x = 0 :=
      fun x => le_antisymm (le_of_not_gt fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (μ.nn _)
    have := μ.total
    simp [he] at this
  obtain ⟨x,hx,hg⟩ := exists_max_image S f hn
  exact ⟨x,(mem_filter.mp hx).2,(μ.bound (g:=fun _ => f x) fun y hy =>
    hg y (mem_filter.mpr ⟨mem_univ _,hy⟩)).trans_eq (μ.const _)⟩
end Law

def tosses (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (ho : ∀ i, q i ≤ 1) :=
  Law.pi fun i => Law.coin (q i) (hq i) (ho i)

def active (z : I → Bool) := univ.filter fun i => z i

omit [DecidableEq I] in
@[simp] theorem activated (z : I → Bool) (i : I) :
    i ∈ active z ↔ z i := by simp [active]

variable (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (ho : ∀ i, q i ≤ 1)

theorem live (i : I) :
    (tosses q hq ho).E (fun z => flag (i ∈ active z)) = q i := by
  simp only [activated]
  unfold tosses
  rw [Law.one _ i (fun v => flag (v = true)),Law.toss]
  simp

theorem joint_live {i j : I} (h : j ≠ i) :
    (tosses q hq ho).E (fun z => flag (i ∈ active z)*flag (j ∈ active z)) = q i*q j := by
  simp only [activated]
  unfold tosses
  rw [Law.two _ (Ne.symm h) (fun v => flag (v = true)) (fun v => flag (v = true)),Law.toss,Law.toss]
  simp

theorem paid (z : I → Bool) (hz : 0 < (tosses q hq ho).mass z)
    (i : I) (hi : i ∈ active z) : 0 < q i := by
  rcases (hq i).eq_or_lt with he|h
  · have hm : (tosses q hq ho).mass z = 0 := by
      apply prod_eq_zero (mem_univ i)
      simp [Law.coin,(activated _ _).mp hi,←he]
    exact False.elim (hz.ne' hm)
  exact h

def loss (S : I → Finset X) (q : I → ℝ) :=
  ∑ i, ∑ j ∈ univ.erase i, q i*q j*↑(S i ∩ S j).card

include hq ho in
theorem rounding (S : I → Finset X) (x : X → Color) (c : ℝ)
    (hs : ∀ i, 0 < q i → good (S i) x) :
    ∃ D : Finset I, good (D.biUnion S) x ∧
      (∑ i, q i * (fresh (S i) x - c)) - loss S q ≤ earn S x D - c*D.card := by
  let μ := tosses q hq ho
  obtain ⟨z,hz,he⟩ := μ.choose (fun z => earn S x (active z) - c*(active z).card)
  refine ⟨active z,?_,le_trans ?_ he⟩
  · intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact hs i (paid q hq ho z hz i hi) _ hv
  rw [Law.minus,Law.mul]
  have hsize : μ.E (fun z => ↑(active z).card) = ∑ i, q i := by
    have ha : ∀ z : I → Bool, ↑(active z).card = ∑ i, flag (i ∈ active z) := by
      intro z
      rw [sum_flags,filter_mem_eq_inter,univ_inter]
    simp_rw [ha]
    rw [Law.sum _ _ (fun i z => flag (i ∈ active z))]
    exact sum_congr rfl fun i _ => live q hq ho i
  rw [hsize]
  apply le_trans _ (sub_le_sub (μ.mono (fun z => charge S x (active z))) (le_refl _))
  rw [Law.minus,Law.sum _ _ (fun i z => flag (i ∈ active z)*fresh (S i) x),
    Law.sum _ _ (fun i z => ∑ j ∈ univ.erase i,
      (flag (i ∈ active z)*flag (j ∈ active z))*↑(S i ∩ S j).card)]
  have hl : (∑ i, μ.E (fun z => ∑ j ∈ univ.erase i,
      (flag (i ∈ active z)*flag (j ∈ active z))*↑(S i ∩ S j).card)) = loss S q := by
    refine sum_congr rfl fun i _ => ?_
    rw [Law.sum _ _ (fun j z => (flag (i ∈ active z)*flag (j ∈ active z))*↑(S i ∩ S j).card)]
    refine sum_congr rfl fun j hj => ?_
    rw [Law.mul',joint_live q hq ho (mem_erase.mp hj).1]
  rw [hl]
  simp only [μ,Law.mul',live,mul_sub,sum_sub_distrib,←sum_mul]
  exact le_of_eq (by ring)

end
end Typical.Boxes

import SixtyFiveHit
import QuadOpposite

/-!
# Half measures on at least thirteen labels below nine halves
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- Without even a two-point sample, every point on a largest trace
has a witness extending to any prescribed exterior label. -/
theorem Family.all_extensions {l : I}
    (ho : ∀ i, Pure H W w T (f i))
    (hn : ¬ HalfSample f P) (hq : RowAt f P Q)
    (hu : ∀ R, RowAt f P R → R.card ≤ Q.card)
    (hl : l ∈ P \ Q) (hi : i ∈ Q) :
    ∃ R, RowAt f Q R ∧ i ∈ R ∧ through W f Q R l := by
  obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
  obtain ⟨A,ha,hia,hla⟩ : ∃ A, RowAt f P A ∧ i ∈ A ∧ l ∈ A := by
    by_contra! h
    apply hn
    apply HalfSample.single (insert_subset (hq.sub.1 hi) (singleton_subset_iff.mpr hl))
      (insert_nonempty i {l})
    intro R hr
    have ht : ({i,l} ∩ R : Finset I).card < ({i,l} : Finset I).card := by
      refine card_lt_card ⟨inter_subset_left,fun ht => ?_⟩
      exact h R hr (mem_inter.mp (ht (mem_insert_self _ _))).2 (mem_inter.mp (ht (by simp))).2
    have he : i ≠ l := fun e => hl' (e ▸ hi)
    rw [card_pair he] at ht ⊢
    omega
  obtain ⟨v,he⟩ := ha.witness
  have hmem : v ∈ W := by
    obtain ⟨j,hj,hj'⟩ := ha.some_out
    exact (ho j).1 (by
      by_contra hv
      exact hj' (he ▸ mem_omissions.mpr ⟨hj,hv⟩))
  have hi' : i ∈ omissions f Q v := by
    rw [omissions_inside hq.sub.1,he]
    exact mem_inter.mpr ⟨hi,hia⟩
  have hr : RowAt f Q (omissions f Q v) := by
    refine ⟨⟨filter_subset _ _,fun h => ?_⟩,⟨i,hi'⟩,v,rfl⟩
    rw [omissions_inside hq.sub.1,he] at h
    have ht := (card_le_card (insert_subset hla (h.trans inter_subset_right))).trans (hu A ha)
    rw [card_insert_of_notMem hl'] at ht
    omega
  exact ⟨_,hr,hi',v,mem_filter.mpr ⟨hmem,hr⟩,rfl,
    (mem_omissions.mp (he.symm ▸ hla : l ∈ omissions f P v)).2⟩

theorem Family.balance_thirteen (a : Family W w f T)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hs : Separated w f P)
    (hb : 13 ≤ P.card) (hz : left W w f T P < 9/2) : HalfSample f P := by
  by_contra hn
  have bound (S) (hS : RowAt f P S) : S.card ≤ 8 :=
    (a.count_restriction hw hr hc ho S).trans
      (at_most_eight (a.remaining hS.ne) (by linarith only [a.price_drop hS,hz]))
  have small (Q) (hQ : RowAt f P Q) : Q.card ≤ 7 := by
    by_contra! t
    have he : Q.card = 8 := le_antisymm (bound Q hQ) t
    have hv (S) (hS : RowAt f Q S) : S.card ≤ 4 := a.four_below_three
      (by linarith only [a.price_drop hQ,a.price_drop hS,hz])
    have hm : mass w ((living W f P).filter fun v => omissions f P v ⊂ Q) < 1 := by
      rcases hb.eq_or_lt with h|h
      · exact a.quad_small hw hr hc ho hs h.symm hz hQ he
      exact a.thirty_pure hw hr hc ho h hz hQ he hv
    obtain ⟨l,hl,hl'⟩ := hQ.some_out
    have hl₀ : l ∈ P \ Q := mem_sdiff.mpr ⟨hl,hl'⟩
    exact a.thirty_corner ho hs hz hQ he hv hm hl₀
      (fun _ => Family.all_extensions ho hn hQ (by rw [he];exact bound) hl₀)
  obtain ⟨Q,hq,he⟩ : ∃ Q, RowAt f P Q ∧ P.card < 2*Q.card := by
    by_contra! h
    apply hn
    refine HalfSample.single (Subset.rfl : P ⊆ P) (card_pos.mp (by omega)) ?_
    intro R hR
    rw [inter_eq_right.mpr hR.sub.1]
    exact h R hR
  have := small Q hq
  exact a.quad_seven hw hr hc ho hs (by omega) hz small hq (by omega)
    (fun _ hl _ => Family.all_extensions ho hn hq (by rw [show Q.card = 7 by omega];exact small) hl)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

import FragmentCover

/-!
# From the weighted union closure to an integral cover with no empty generator
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


@[simp] theorem hull_nil : hull (∅ : Graph V) = {∅} := by
  ext X
  rw [in_hull, mem_singleton]
  simp [Finset.eq_empty_iff_forall_notMem]

@[simp] theorem book_nil (q : V → ℝ) (t : ℝ) :
    book ∅ q t = 1 := by simp [book,monomial]

theorem dyadic (h : r < 2^n) (he : ∀ E ∈ H, E.Nonempty) (hr : ∀ E ∈ H, E.card ≤ r)
    (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, q v ≤ 1/2) :
    ∃ G, Covers G H ∧ price q G ≤
      Real.log (book H q (12*n)) - Real.log (book H q 4) := by
  induction n generalizing H r with
  | zero =>
    have hem : H = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro E hm
      have hs := card_pos.mpr (he E hm)
      have hu := hr E hm
      simp only [pow_zero] at h
      omega
    subst H
    exact ⟨∅, by simp [Covers], by simp [price]⟩
  | succ n ih =>
    rw [pow_succ] at h
    have hh : r / 2 < 2^n := by omega
    have ht : 0 ≤ 12 * (n : ℝ) := by positivity
    obtain ⟨X,hx,hb⟩ := select hr hq ht
    obtain ⟨G,hg,hg'⟩ := ih (H := small H r X) hh
      (fun _ hf => (lives (mem_filter.mp hf).1).2)
      (fun _ hf => (mem_filter.mp hf).2)
    refine ⟨_, extend he hx hg, ?_⟩
    have hp : 0 < book H q (12 + 12 * n) := zero_lt_one.trans_le (book_one hq (by positivity) _)
    have hu : 0 < book H q 4 := zero_lt_one.trans_le (book_one hq (by norm_num) _)
    unfold ratio at hb
    rw [Real.log_div hp.ne' hu.ne'] at hb
    rw [Nat.cast_succ, show 12*((n : ℝ)+1) = 12 + 12*n by ring]
    have hn : 0 ≤ Real.log (book (small H r X) q 4) :=
      Real.log_nonneg (book_one hq (by norm_num) _)
    refine (subadd hq _ _).trans ?_
    have hcost := subadd hq (pins X) (big H r X)
    linarith [price_pins hw X]

theorem integral (he : ∀ E ∈ H, E.Nonempty) (hr : ∀ E ∈ H, E.card ≤ r)
    (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, q v ≤ 1/2) :
    ∃ G, Covers G H ∧ price q G ≤
      Real.log (book H q (12*(r.log2+1:ℝ))) - Real.log (book H q 4) := by
  simpa only [Nat.cast_add,Nat.cast_one] using dyadic Nat.lt_log2_self he hr hq hw

end
end Flagship.Containers.Fragments

import EntryBound

/-!
# Propagation of all traces under an adjacent-ratio estimate
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


theorem tracked_zero (h j : ℕ) (hf : A.Nonempty) (hd : 0 ≤ d) (x : ℝ) (F : Finset (Point n)) :
    Tracked A F h j 0 x d := by
  intro s _ G hg
  cases s with
  | zero => exact zero_trace A F G 0 h j hd x
  | succ s =>
    have he : G.filter (· ⊆ (∅ : Point n)) = ∅ := by
      refine eq_empty_of_forall_notMem fun E hE => ?_
      obtain ⟨h,h'⟩ := mem_filter.mp hE
      have hh := card_le_card h'
      rw [hg E h,card_empty] at hh
      omega
    rw [traces,law_empty hf,inside,he,card_empty,Nat.cast_zero,mul_zero]
    have := factor_pos (s+1)
    have := tracked_nn A F h j 0 hd
    simp only [traceRate,Nat.cast_zero,mul_zero,zero_div,zero_pow (by omega : s+1 ≠ 0),zero_mul,zero_add]
    unfold passing
    positivity

theorem payment_step (hi : i < j) (hd : 0 ≤ d) (h s : ℕ) :
    ((i:ℝ)+1)* addition h j s d ≤ ((s:ℝ)+1)*passing h j (s+1) d := by
  have hp : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  have he : (j:ℝ)*addition h j s d = passing h j (s+1) d := by
    rw [addition,passing,passing,pow_succ]
    ring
  rw [←he]
  exact (mul_le_mul_of_nonneg_right hp (by unfold addition passing; positivity :
    0 ≤ addition h j s d)).trans (le_mul_of_one_le_left (by unfold addition passing; positivity)
      (le_add_of_nonneg_left (by positivity)))

theorem Tracked.next (hh : Tracked A F h j i x d)
    (ha : Uniform A j) (hi : i < j) (hn : 0 < n)
    (ht : TraceTest A F h j d) (hx : 1 ≤ x) (hd : 0 ≤ d)
    (hp : tracked A F h j i d ≤ x*tracked A F h j (i+1) d) :
    Tracked A F h j (i+1) x d := by
  intro s hs G hg
  cases s with
  | zero => exact zero_trace _ _ _ _ _ _ hd _
  | succ s =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (s:ℝ)+1)
    apply (traces_step ha hi hg hs F).trans
    apply (mul_le_mul_of_nonneg_left (observe_upper hn hi hd hs hg ht hh)
      (by positivity : 0 ≤ (i:ℝ)+1)).trans
    rw [mul_add,mul_add ((s:ℝ)+1),←mul_assoc,←mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (entry_next hx
      (tracked_nn A F h j i hd) hp i s n) (by positivity)) (payment_step hi hd h s)

end
end Typical.Survival

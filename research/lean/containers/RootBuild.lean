import RootCopies

/-!
# Attaining the rank recursion at every reciprocal integer
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

theorem seq_pos (ha : 0 < a) (hq : 0 < q) (n : ℕ) : 0 < sequence a q n := by
  induction n with
  | zero => rw [sequence]; positivity
  | succ n ih =>
    have hp {y : ℝ} (h : 0 < y) : 0 < chance y :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
    rw [sequence]
    apply div_pos _ hq
    apply lt_of_not_ge
    intro hn
    have ht := chance_order.mpr hn
    rw [joint_exact ha.le,show chance 0 = 0 by simp [chance]] at ht
    exact not_lt.mpr ht (mul_pos (hp ha) (hp ih))

theorem complete_tree {m : ℕ} (hm : 0 < m) (hq : m*q = 1) (n : ℕ) :
    ∃ (T : Type) (_ : DecidableEq T) (_ : Infinite T) (A : Graph T) (U : Finset T),
    Nested A ∧ ranked A U (n+1) ∧ Heavy q 1 A ∧
    ∀ a, 0 ≤ a → loss (odds a) A U = sequence a q n := by
  have hp : 0 < q :=
    pos_of_mul_pos_right (show 0 < (m:ℝ)*q by rw [hq]; norm_num) (by positivity)
  have hu : q ≤ 1 := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  let _ : NeZero m := ⟨hm.ne'⟩
  have step {T : Type} [DecidableEq T] [Infinite T] (A : Graph T) (U : Finset T) (j : ℕ)
      (hn : Nested A) (hr : ranked A U (j+1)) (hh : Heavy q q A)
      (he : ∀ a, 0 ≤ a → loss (odds a) A U = q * sequence a q j) :
      ∃ (T : Type) (_ : DecidableEq T) (_ : Infinite T) (A : Graph T) (U : Finset T),
      Nested A ∧ ranked A U (j+1) ∧ Heavy q 1 A ∧
      ∀ a, 0 ≤ a → loss (odds a) A U = sequence a q j := by
    have h := spread_roots hm hq hn hr hh le_rfl (he 0 le_rfl)
    exact ⟨T × Fin m,inferInstance,inferInstance,_,_,h.1,h.2.1,h.2.2.1,
      fun a ha => (spread_roots hm hq hn hr hh ha (he a ha)).2.2.2⟩
  induction n with
  | zero =>
    have hr : ranked ({{0}} : Graph ℕ) {0} (0+1) := by simp [ranked]
    refine step ({{0}} : Graph ℕ) {0} 0 (by simp [Nested]) hr ?_ ?_
    · intro G hg
      obtain ⟨D,hd,hs⟩ := hg.1 {0} (by simp)
      obtain ⟨w,hw⟩ := (hg.2 _ hd).1
      have hw' := mem_singleton.mp (hs hw)
      subst w
      have hD := Subset.antisymm hs (singleton_subset_iff.mpr hw)
      exact pay_atom hp.le (hD ▸ hd : {0} ∈ G)
    · intro a ha
      rw [end_loss ha hr.base (mem_singleton_self 0) (by simp) (by simp [spokes]),
        sequence,mul_div_cancel₀ _ hp.ne']
  | succ n ih =>
    obtain ⟨T,dt,it,A,U,hn,hr,hh,he⟩ := ih
    obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset U
    refine step _ _ _ (hn.plant v) (plant_rank hr v) (plant_heavy hh hp.le hu v) ?_
    intro a ha
    rw [plant_loss hr hv ha,he a ha,sequence,mul_div_cancel₀ _ hp.ne']

end Shadow

end
end Flagship.Containers.Routing

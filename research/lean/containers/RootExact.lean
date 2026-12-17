import RootBuild

/-!
# Unit integral price and a single family attaining all intensities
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

theorem nested_attainment {m : ℕ} (hm : 0 < m) (hq : m*q = 1) (n : ℕ) :
    ∃ (T : Type) (_ : DecidableEq T) (A : Graph T) (U : Finset T),
    Nested A ∧ ranked A U (n+1) ∧ Heavy q 1 A ∧ (∃ G, Covers G A ∧ bill q G = 1) ∧
    ∀ a, 0 ≤ a → coin U (chance a) (okay A) = Real.exp (-sequence a q n) := by
  obtain ⟨T,dT,_,A,U,h,hr,hh,he⟩ := complete_tree hm hq n
  have hp : 0 < q :=
    pos_of_mul_pos_right (show 0 < (m:ℝ)*q by rw [hq]; norm_num) (by positivity)
  refine ⟨T,dT,A,U,h,hr,hh,?_,?_⟩
  · obtain ⟨G,hg,hb⟩ := nested_rate h hr zero_le_one hp
    rw [he 1 zero_le_one] at hb
    refine ⟨G,hg,le_antisymm ?_ (hh _ hg)⟩
    exact le_of_mul_le_mul_left (by simpa using hb :
      sequence 1 q n * bill q G ≤ sequence 1 q n * 1) (seq_pos zero_lt_one hp _)
  · intro a ha
    obtain ⟨hz,hl⟩ := log_okay (fun E hh => (hr E hh).1) ha U
    rw [coin_intensity,← he a ha,← hl,Real.exp_log hz]

theorem certain (W : Finset V) (f : Finset V → ℝ) : coin W 1 f = f W := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin]
  | @insert v W hv ih => simp [coin_insert hv,ih]

theorem nested_tail (h : Nested H) (hh : Based H W)
    (hq : 0 < q) (hp : 0 ≤ p) (hu : p ≤ 1) (hb : 0 ≤ b)
    (hc : b*q ≤ p*chance b) (hy : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(b*y)) := by
  rcases hu.eq_or_lt with rfl|hu
  · rw [certain]
    rcases H.eq_empty_or_nonempty with he|hne
    · subst H
      have h := hy ∅ (own_cover (by simp))
      rw [bill_none] at h
      exact (show okay (∅ : Graph V) W ≤ 1 by simp [okay,Legal]).trans
        (Real.one_le_exp (by nlinarith))
    obtain ⟨E,he⟩ := hne
    have hn : ¬Legal H W := fun h => h E he (hh E he).2
    simpa [okay,hn] using (Real.exp_pos (-(b*y))).le
  let a := -Real.log (1-p)
  have ha : 0 ≤ a := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
  have h₀ : chance a = p := by simp [chance,a,Real.exp_log (sub_pos.mpr hu)]
  obtain ⟨G,hg,hd⟩ := h.pays hh ha hb hq (by rwa [h₀])
  obtain ⟨hz,he⟩ := log_okay (fun E hx => (hh E hx).1) ha W
  rw [← h₀,coin_intensity,←Real.log_le_iff_le_exp hz,he,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left (hy _ hg) hb).trans hd

end Shadow

end
end Flagship.Containers.Routing

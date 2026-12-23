import WalkSingle

/-!
# Upper bound on the single-edge price with the empty rows retained
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


open Real
namespace Single

theorem point_upper [Fintype V] [Nonempty V] (hm : 0 < m) (hy : 0 ≤ y)
    (j : ℕ) (Z : Finset (V × Fin m)) :
    τ y (induced (blow {univ} m) Z) ≤
      y * (j*(∏ v, passes (↑(0:ℕ)) (counts Z v)) + m*(∏ v, passes j (counts Z v))) := by
  have h : ranked ({univ} : Graph V) univ (Fintype.card V) := by simp [ranked]
  rw [compression h hm hy,indicator,indicator]
  suffices ∃ v : V, (counts Z v:ℝ) ≤ j*(if ∀ v, 0 < counts Z v then 1 else 0) +
      m*(if ∀ v, j < counts Z v then 1 else 0) by
    obtain ⟨v,hv⟩ := this
    exact (singleton_budget univ_nonempty (mem_univ v)).trans (mul_le_mul_of_nonneg_left hv hy)
  by_cases hj : ∀ v, j < counts Z v
  · let v := Classical.arbitrary V
    have hc : counts Z v ≤ m := (card_le_univ _).trans (Fintype.card_fin _).le
    refine ⟨v,?_⟩
    rw [if_pos (show ∀ v, 0 < counts Z v from fun v => Nat.zero_le _ |>.trans_lt (hj v)),
      if_pos hj,mul_one,mul_one]
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  rw [if_neg hj,mul_zero,add_zero]
  split
  next =>
    push Not at hj
    obtain ⟨v,hv⟩ := hj
    exact ⟨v,by simpa using hv⟩
  next hz =>
    push Not at hz
    obtain ⟨v,hv⟩ := hz
    exact ⟨v,by simp [Nat.eq_zero_of_le_zero hv]⟩

theorem upper (hm : 0 < m) (hr : 0 < r) (j : ℕ) :
    capacity m r ≤ (j:ℝ)*survival m r + m*(1-rare m j)^r := by
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  refine csSup_le (affordable_ne _ _) fun x hx => ?_
  rcases hx with hx|⟨hx,h⟩
  · rw [hx]
    have h₁ := survive_pos hm r
    have h₂ := sub_nonneg.mpr (rare_bounds m j).2
    positivity
  have hh := law_mono (W := (univ : Finset (Fin r × Fin m))) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (fun Z _ => point_upper hm (by positivity : 0 ≤ 1/x) j Z)
  rw [law_scale,law_pair,avg_pass,avg_pass,Fintype.card_fin,Nat.cast_zero,rare_zero,
    one_div,inv_mul_eq_div] at hh
  rw [one_div] at h
  exact (one_le_div hx).mp (h.trans hh)

theorem live (hm : 0 < m) (hr : 0 < r) :
    survival m r ≤ capacity m r ∧
    capacity m r ≤ survival m r + m*(1-(1+m)*zero m)^r := by
  constructor
  · simpa [survival,rare_zero] using lower hm hr 0
  simpa [rare_one] using upper hm hr 1

end Single

end
end Flagship.Containers.Routing.Half.Walk

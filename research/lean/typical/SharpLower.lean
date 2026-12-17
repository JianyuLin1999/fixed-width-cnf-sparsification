import SolutionTails

/-!
# Sharp lower bound for a typical positive input

The final statement has no numerical-parameter witness and no assumed
random-host regularity. Its only limit hypotheses concern the number of
pieces and the deterministic dictionary size.
-/
namespace Typical.Moments
open Finset Extensions Filter Induced Signal Face
open scoped Classical Topology
noncomputable section
variable {k n i j L : ℕ} {H D : Graph n k} {u : ℝ}

def band (i j : ℕ) (S : Finset (Point n)) := S.filter fun X => i ≤ X.card ∧ X.card ≤ j

theorem count_band (i j : ℕ) (S : Finset (Point n)) :
    ((band i j S).card:ℝ) = ∑ t ∈ Icc i j, ((S.filter fun X => X.card = t).card:ℝ) := by
  have hm (X) (hx : X ∈ band i j S) : X.card ∈ Icc i j :=
    mem_Icc.mpr (mem_filter.mp hx).2
  have hh := sum_fiberwise_of_maps_to (g:=fun X : Point n => X.card) hm (fun _ => (1:ℝ))
  rw [← show (∑ _X ∈ band i j S, (1:ℝ)) = (band i j S).card by simp,← hh]
  refine sum_congr rfl fun t ht => ?_
  have he : (band i j S).filter (fun X => X.card = t) = S.filter (fun X => X.card = t) := by
    ext X
    simp only [band,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ mem_Icc.mp ht⟩,h.2⟩⟩
  rw [he]
  simp

theorem near_band (hu : 0 ≤ u)
    (hm : ∀ t, i ≤ t → t ≤ j → ((nearLayer H D t L).card:ℝ) ≤ u*(layer t H).card) :
    ((band i j (close (edges n k) D L (solutions (edges n k) H))).card:ℝ) ≤
      u*(solutions (edges n k) H).card := by
  have hs : band i j (solutions (edges n k) H) ⊆ solutions (edges n k) H := filter_subset _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) hu)
  rw [count_band,count_band,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have he : (close (edges n k) D L (solutions (edges n k) H)).filter
      (fun X => X.card = t) = nearLayer H D t L := by
    ext X
    simp only [nearLayer,layer,close,mem_filter]
    exact and_right_comm
  rw [he]
  exact hm _ (mem_Icc.mp ht).1 (mem_Icc.mp ht).2

theorem add_tails {q : ℕ} (hiq : i ≤ q) (hu : 0 ≤ u)
    (hm : ∀ t, i ≤ t → t ≤ j → ((nearLayer H D t L).card:ℝ) ≤ u*(layer t H).card)
    (ht : ((below q H).card:ℝ)+(tail j H).card ≤ u*(solutions (edges n k) H).card) :
    ((close (edges n k) D L (solutions (edges n k) H)).card:ℝ) ≤
      2*u*(solutions (edges n k) H).card := by
  let T := close (edges n k) D L (solutions (edges n k) H)
  have hs : T ⊆ band i j T ∪ (below q H ∪ tail j H) := by
    intro X hx
    have hh := (mem_filter.mp hx).1
    by_cases hq : X.card < q
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hh,hq⟩))
    by_cases hj : j < X.card
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hh,hj⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hx,by omega,by omega⟩)
  have hh : (T.card:ℝ) ≤ (band i j T).card + (((below q H).card:ℝ)+(tail j H).card) := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  apply hh.trans
  exact (add_le_add (near_band hu hm) ht).trans_eq (by ring)

theorem transfer (hk : 2 ≤ k) (hp : k ≤ i)
    {A C ε : ℝ} (ha : 0 < A) (hc : A < C) (he : 0 < ε) :
    Transfers k i A C ε := by
  have hC := ha.trans hc
  obtain ⟨β,hb,hb'⟩ := exists_between ((div_lt_one hC).mpr hc)
  have hβ := (div_pos ha hC).trans hb
  obtain ⟨γ,hg,hg',h⟩ := choose_upper hk hβ.le hb'
  have hm := middle_whp hk hp ha he hβ hb' hg hg'.le h
    (show A < C*β by linarith [(div_lt_iff₀ hC).mp hb])
  apply WHP.mono (hm.and (cheap_tails hk hβ hb' hg A))
  filter_upwards with n H hH D _ hclose
  by_contra hd
  have hu := price_pos A (scale k n)
  have hsmall := add_tails (anchor_le k i β n) (by positivity) (hH.1 D hd) hH.2
  have hs : (0:ℝ) < (solutions (edges n k) H).card :=
    Nat.cast_pos.mpr (card_pos.mpr (empty_clique (by omega) H))
  linarith [mul_pos hu hs]

end
end Typical.Moments

namespace Typical
open Finset Filter Induced Signal
open scoped Classical Topology
noncomputable section

/-- Strong converse for arbitrary fixed dictionaries on random positive inputs.
Logarithms of the piece count are natural. The dictionary budget is in bits. -/
theorem lower_sharp {k : ℕ} {α δ ε : ℝ} {M : ℕ → ℕ}
    (hk : 2 ≤ k) (hα : 0 ≤ α) (hd : 0 ≤ δ) (hd' : δ < 1) (he : 0 < ε)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α))
    (D : ∀ n, Dictionary n)
    (budget : ∀ᶠ n : ℕ in atTop, ((D n).card : ℝ) ≤
      (2 : ℝ)^((Real.exp (-(k : ℝ)*α)-ε) * n.choose k)) :
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) δ)) atTop (𝓝 0) :=
  via_transfer hk hα hd hd' he
    (fun _ hp _ _ ha hc => Moments.transfer hk hp ha hc he) rate D budget

end
end Typical

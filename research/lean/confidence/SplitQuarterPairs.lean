import SplitGridCosts

/-!
# Two-label intersections at low residual cost
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.grid_two (h : Family W w f T)
    (hu : left W w f T J < 2) : J.card ≤ 2 := by
  by_cases hc : 1 < J.card
  case neg => omega
  obtain ⟨P,Q,p,_⟩ := h.oriented hc
  have cut {R} (hr : RowAt f J R) : (R.card:ℝ) ≤ 1 := by
    by_contra! hs
    have hn : 1 < R.card := by exact_mod_cast hs
    obtain ⟨U,hh⟩ := h.exists_row hn
    linarith [h.remaining hh.ne,h.price_drop hh,h.price_drop hr]
  have hh : extra W w f J P < 2 := by
    linarith [left_drop (T:=T) (w:=w) (W:=W) p.first le_rfl,h.remaining p.first.ne]
  have ht : (J.card:ℝ) < 3 := by
    linarith [h.sides p,cut p.first,mul_le_mul_of_nonneg_left (cut p.second)
      (zero_le_one.trans (h.gain p.first))]
  have : J.card < 3 := by exact_mod_cast ht
  omega

theorem Family.omit_two (h : Family W w f T) (hu : left W w f T J < 3)
    (hi : i ∈ J) {v : V} (hv : v ∈ f i) :
    (omissions f J v).card ≤ 2 := by
  by_cases hn : (omissions f J v).Nonempty
  · have hr : RowAt f J (omissions f J v) :=
      ⟨⟨filter_subset _ _,fun hh => (mem_omissions.mp (hh hi)).2 hv⟩,hn,v,rfl⟩
    exact h.grid_two (by linarith [h.price_drop hr])
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  decide

theorem Family.pair_pattern (h : Family W w f T) (hu : left W w f T J < 3)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hne : j ≠ k)
    {v : V} (hv : v ∈ f i) (ha : v ∉ f j) (hb : v ∉ f k) :
    omissions f J v = {j,k} := by
  symm
  refine eq_of_subset_of_card_le (insert_subset (mem_omissions.mpr ⟨hj,ha⟩)
    (singleton_subset_iff.mpr (mem_omissions.mpr ⟨hk,hb⟩))) ?_
  rw [card_pair hne]
  exact h.omit_two hu hi hv

theorem Family.pair_presence (h : Family W w f T) (hu : left W w f T J < 3)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hne : j ≠ k)
    {v : V} (hv : v ∈ f i) (ha : v ∉ f j) (hb : v ∉ f k) :
    RowAt f J {j,k} := by
  have he := h.pair_pattern hu hi hj hk hne hv ha hb
  rw [←he]
  exact ⟨⟨filter_subset _ _,fun hh => (mem_omissions.mp (hh hi)).2 hv⟩,
    ⟨j,mem_omissions.mpr ⟨hj,ha⟩⟩,v,rfl⟩

theorem Family.pair_hit (h : Family W w f T) (hu : left W w f T J < 3)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hne : j ≠ k)
    {v : V} (hv : v ∈ f i) (ha : v ∉ f j) (hb : v ∉ f k)
    (hl : l ∈ J) (hlj : l ≠ j) (hlk : l ≠ k) : v ∈ f l := by
  by_contra hh
  have hem : l ∈ omissions f J v := mem_omissions.mpr ⟨hl,hh⟩
  rw [h.pair_pattern hu hi hj hk hne hv ha hb] at hem
  simp [hlj,hlk] at hem

theorem OnGrid.separator (g : OnGrid w 4) (hs : Separated w f J)
    (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    5/4 ≤ mass w (f i \ f j) := by
  obtain ⟨n,hn⟩ := g.total (f i \ f j)
  norm_num at hn
  have hx : 4 < n := by exact_mod_cast (show (4:ℝ) < n by linarith [hs _ hi _ hj hne])
  have : (5:ℝ) ≤ n := by exact_mod_cast hx
  linarith

theorem Family.pair_cap (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    extra W w f J {i,j} + 5/4 ≤ left W w f T J := by
  have he := h.directed_left (show i ∈ ({i,j} : Finset I) by simp) (by simp : j ∈ ({i,j} : Finset I))
  have hl := g.separator hs hi hj hne
  have hz := extra_add (W:=W) (f:=f) (w:=w) (insert_subset hi (singleton_subset_iff.mpr hj))
  unfold left at *
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

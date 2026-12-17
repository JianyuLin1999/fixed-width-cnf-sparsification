import ChargeSets

/-!
# A single step for every assignment

Choose a subset of the prescribed size inside the unused vertices. The
simultaneous pair sampler removes a bounded vertex set. Only a bounded
number of regions own any removed vertex, so they can be skipped.
-/
namespace Typical.FirstWindow
open Finset Extensions Signal Induced Blocks Packing Profile Filter Links Face
open scoped Classical Topology
noncomputable section
variable {n j s : ℕ} {H R : Graph n 2} {x y z u q d γ c : ℝ}
variable {I : Finset (Graph n 2)} {F : Graph n 2 → Point n}

def Advance (H : Graph n 2) (I : Finset (Graph n 2)) (x z q : ℝ) : Prop :=
  ∀ F : Graph n 2 → Point n, (↑I : Set (Graph n 2)).PairwiseDisjoint F →
    (I.biUnion F).card + x*(n:ℝ) < n →
    ∃ R ∈ I, ∃ v, v ∉ I.biUnion F ∧
      ((occupied H R (F R)).card:ℝ) + (z/4 - (F R).card*q/16)*n.choose 2 ≤
        ((occupied H R (insert v (F R))).card:ℝ)

def omitted (x q : ℝ) := exceptions 2 (Links.ratio 2^2) ((q-x^2)/2)

theorem advance (hx : 0 < x) (hx' : x ≤ 1)
    (hn : (omitted x q:ℝ)+1 ≤ (x-c)*n)
    (hH : Smooth (q-x^2) H) (hf : Forcing s (omitted x q) γ c d z u n H)
    (h : Listed H I s (sizeAt 2 γ n) u d (leak γ n)) :
    Advance H I x z q := by
  intro F hF hsize
  let A := I.biUnion F
  have hA : (A.card:ℝ) + ((univ \ A).card:ℝ) = n := by
    rw [← Nat.cast_add,add_comm,card_sdiff_add_card_eq_card (subset_univ _),
      card_univ,Fintype.card_fin]
  have hl : (maskSize x n:ℝ) ≤ x*n := Nat.floor_le (by positivity)
  have ha : maskSize x n ≤ (univ \ A).card := Nat.cast_le.mp
    (show (maskSize x n:ℝ) ≤ (univ \ A).card by linarith)
  obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr ha
  obtain ⟨hu,he⟩ := mem_powersetCard.mp hU
  obtain ⟨B,hB,hb⟩ := hH (edges n 2 U)
  have hsub : c*n ≤ ((U \ B).card:ℝ) := by
    have hh : (B.card:ℝ) ≤ omitted x q := Nat.cast_le.mpr hB
    have hh' : x*n < (U.card:ℝ)+1 := by rw [he]; exact Nat.lt_floor_add_one _
    have h' := (Nat.cast_le (α:=ℝ)).mpr (card_le_card_sdiff_add_card (s:=U) (t:=B))
    rw [Nat.cast_add] at h'
    linarith only [hh,hh',h',hn]
  obtain ⟨R,hr,hr',v,hv,hv'⟩ := hf I h (U \ B) hsub (blocked I F B)
    ((blocked_card hF B).trans hB)
  obtain ⟨hv,hvb⟩ := mem_sdiff.mp hv
  have hnot := (mem_sdiff.mp (hu hv)).2
  have hd : Disjoint (F R) B := by
    by_contra hd
    exact hr' (mem_filter.mpr ⟨hr,hd⟩)
  refine ⟨R,hr,v,hnot,gain hv'.le ?_⟩
  intro w hw
  have hne : v ≠ w := fun he => hnot (mem_biUnion.mpr ⟨R,hr,he.symm ▸ hw⟩)
  have hd' : Disjoint ({v,w} : Point n) B := by
    simp only [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨hvb,disjoint_left.mp hd hw⟩
  have hp := hb {v,w} (mem_sets.mpr (card_eq_two.mpr ⟨v,w,hne,rfl⟩)) hd'
  have hh : edges n 2 (U \ B) ∩ pairRow H {v,w} ⊆ edges n 2 U ∩ pairRow H {v,w} :=
    inter_subset_inter (edges_mono sdiff_subset) Subset.rfl
  apply (Nat.cast_le.mpr (card_le_card (portion_inter.trans hh))).trans
  apply hp.trans
  linarith only [edge_fraction hx hx' (show (U.card:ℝ) ≤ x*n by rw [he]; exact hl)]

theorem steps (hg : 1 < γ) (hg' : γ < 2) (hx : 0 < x) (hx' : x ≤ 1)
    (hd : 1/4 ≤ d) (h : d < cap γ*x^2)
    (hz : d < z) (hz' : z < x^2) (hq : x^2 < q) :
    ∃ w : ℝ, 0 < w ∧ ∀ u, u ≤ w → ∀ s : ℕ, WHP 2 fun n H =>
      ∀ I, Listed H I s (sizeAt 2 γ n) u d (leak γ n) → Advance H I x z q := by
  obtain ⟨c,a,b,hc,hc',ha,hb,hb',hd',hz''⟩ := select hg hg'.le hx hd h hz'
  obtain ⟨w,hw,hW⟩ := forcing (omitted x q) hg hg' hc (hc'.le.trans hx') ha hb hb'
    (by linarith : 0 < d) hd' hz hz''
  refine ⟨w,hw,?_⟩
  intro u hu s
  apply ((smooth_whp (sub_pos.mpr hq)).and (hW u hu s)).mono
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    (sub_pos.mpr hc')).eventually_ge_atTop ((omitted x q:ℝ)+1)] with n hn H hH I hI
  exact advance hx hx' hn hH.1 hH.2 hI

end
end Typical.FirstWindow

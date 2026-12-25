import SpectrumTable

/-!
# What the profile system costs before taking a limit
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

theorem pattern_edge (f : Fin (n+1) → Finset V) (he : E.card ≤ r)
    (hh : ∀ i, ¬ Disjoint E (f i)) :
    (E ∩ active f).image (pattern f) ∈ model r (n+1) := by
  have hl (i) : ∃ D ∈ (E ∩ active f).image (pattern f), i ∈ D := by
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (hh i)
    exact ⟨pattern f v,mem_image_of_mem _ (mem_inter.mpr ⟨hv,active_in f i hv'⟩),
      by simpa [pattern] using hv'⟩
  obtain ⟨D,hd,_⟩ := hl 0
  exact mem_filter.mpr ⟨mem_univ _,⟨D,hd⟩,
    card_image_le.trans ((card_le_card inter_subset_left).trans he),hl⟩

theorem transfer_price (hw : ∀ v, 0 < w v) (hr : ranked H W r)
    (hc : Costly H w T) {f : Fin (n+1) → Finset V}
    (ha : ∀ i, Near H W w T δ (f i)) :
    Costly (model r (n+1)) (table f w) (T - (n+1:ℕ) * (2 * δ)) := by
  intro J hj
  choose L hL hkey hget using lifted hw (active f) (pattern f)
  have hrest (i) := (ha i).2.2.2
  choose F hF hcost using hrest
  have hk : Hits (J.biUnion L ∪ univ.biUnion F) H := by
    constructor
    · intro E he
      by_cases hz : ∃ i, Disjoint E (f i)
      · obtain ⟨i,hi⟩ := hz
        obtain ⟨D,hD,hd⟩ := (hF i).1 E (mem_filter.mpr ⟨he,hi⟩)
        exact ⟨D,mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hD⟩),hd⟩
      push Not at hz
      obtain ⟨D,hd,hs⟩ := hj.1 _ (pattern_edge f (hr E he).2.2 hz)
      obtain ⟨R',hR,hr'⟩ := hget D _ inter_subset_right hs
      exact ⟨R',mem_union_left _ (mem_biUnion.mpr ⟨D,hd,hR⟩),hr'.trans inter_subset_left⟩
    intro D hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨B,hb,hb'⟩ := mem_biUnion.mp h
      have he := (hkey B D hb').symm ▸ hj.2 _ hb
      exact image_nonempty.mp he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (hF i).2 D hi
  have hu : Fragments.price w (J.biUnion L) ≤ Fragments.price (table f w) J :=
    (union_cost hw J L).trans (sum_le_sum (fun D _ => hL D))
  have hv : Fragments.price w (univ.biUnion F) ≤ (n+1:ℕ) * (2 * δ) := by
    refine (union_cost hw univ F).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun i _ => hcost i))
  linarith [(hc _ hk).trans (union_bill hw _ _)]

end
end Flagship.Containers.Routing.Precision.Spectrum

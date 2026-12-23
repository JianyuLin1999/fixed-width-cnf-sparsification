import WalkGates

/-!
# A small deletion set misses an entire edge
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


namespace Gates
variable {j : ℕ} {i : Fin n} {u : Fin k} {T : Finset (Fin n)}

def portion (D : Finset (Site n k)) (i : Fin n) := D.filter fun v => v.1 = i

theorem skipped (hk : 0 < k) {D : Finset (Site n k)} (hd : D.card ≤ k)
    (i : Fin n) : ∃ u : Fin k, center k i ∈ D →
        u.val+1 ≤ (portion D i).card ∧ Disjoint (block i u) D := by
  let j₀ : Fin k := ⟨0,hk⟩
  by_cases h : center k i ∈ D
  · let C := portion D i
    have hc : center k i ∈ C := mem_filter.mpr ⟨h,rfl⟩
    have h₀ : C.card ≤ k := (card_filter_le _ _).trans hd
    let top : Fin k := ⟨C.card-1,by omega⟩
    let label : Site n k → Fin k := fun v => v.2.elim j₀ Sigma.fst
    have hl : ((C.erase (center k i)).image label).card < (Iic top).card := by
      rw [Fin.card_Iic]
      exact lt_of_le_of_lt card_image_le ((card_erase_lt_of_mem hc).trans_le
        (show C.card ≤ top.val+1 from by simp [top];omega))
    obtain ⟨u,hu,hs⟩ := not_subset.mp (mt card_le_card hl.not_ge)
    have hh : u.val ≤ C.card-1 := Fin.le_def.mp (mem_Iic.mp hu)
    have hp := card_pos.mpr ⟨_,hc⟩
    refine ⟨u, fun _ => ⟨show u.val+1 ≤ C.card from by omega,disjoint_left.mpr ?_⟩⟩
    intro v hv hd'
    obtain ⟨z,-,rfl⟩ := mem_image.mp hv
    exact hs (mem_image.mpr ⟨leaf i u z,mem_erase.mpr ⟨by simp [center,leaf],
      mem_filter.mpr ⟨hd',rfl⟩⟩,rfl⟩)
  exact ⟨j₀,fun hi => False.elim (h hi)⟩

theorem untouched (hk : 0 < k) {D : Finset (Site n k)} (hd : D.card ≤ k) :
    ∃ E ∈ family n k, Disjoint E D := by
  choose f hf using skipped hk hd
  let S := univ.filter fun i => center k i ∈ D
  have hs : ∑ i ∈ S, ((f i).val+1) ≤ k := by
    refine (sum_le_sum (g:=fun i => (portion D i).card) (fun i hi => (hf i (mem_filter.mp hi).2).1)).trans ?_
    unfold portion
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le _ _).trans hd
  refine ⟨edge S f,member.mpr ⟨S,f,hs,rfl⟩,disjoint_left.mpr ?_⟩
  intro v hv hd'
  rcases mem_union.mp hv with hc|hb
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_univ p,hd'⟩)
  obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hb
  exact disjoint_left.mp (hf p (mem_filter.mp hp).2).2 hm hd'

theorem lower_price (hk : 0 < k) (hn : k < n) :
    (k:ℝ)+1 ≤ τ 1 (family n k) := by
  obtain ⟨G,hg,hp,-⟩ := optimal (rank hn le_rfl).base 1
  obtain ⟨D,hd,h⟩ := pick_points hg
  have hl : k+1 ≤ G.card := by
    by_contra! hh
    obtain ⟨E,he,he'⟩ := untouched hk (hd.trans (Nat.le_of_lt_succ hh))
    obtain ⟨v,hv,hw⟩ := h E he
    exact disjoint_left.mp he' hv hw
  rw [←hp,bill_sum]
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hl

end Gates

end
end Flagship.Containers.Routing.Half.Walk

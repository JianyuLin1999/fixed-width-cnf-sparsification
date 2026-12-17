import StarThinning

/-!
# An induced cost with the actual minimum over integral covers
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


/-- No empty test and no capping at one. We use this only for families of nonempty edges. -/
def τ (q : ℝ) (H : Graph V) : ℝ :=
  sInf {t | ∃ G, Covers G H ∧ bill q G = t}

omit [DecidableEq V] in
theorem optimal (hb : Based H W) (q : ℝ) :
    ∃ G, Covers G H ∧ bill q G = τ q H ∧ Heavy q (τ q H) H := by
  obtain ⟨G,hg,hm⟩ := optimum hb q
  have he : τ q H = bill q G := by
    exact IsLeast.csInf_eq ⟨⟨G,hg,rfl⟩,by rintro _ ⟨A,ha,rfl⟩; exact hm A ha⟩
  exact ⟨G,hg,he.symm,he ▸ hm⟩

omit [DecidableEq V] in
theorem lower (hb : Based H W) (q : ℝ) : Heavy q (τ q H) H := by
  obtain ⟨_,_,_,h⟩ := optimal hb q
  exact h

omit [DecidableEq V] in
theorem cost_mono (hb : Based H W) (hp : 0 ≤ p) (hpq : p ≤ q) : τ p H ≤ τ q H := by
  obtain ⟨G,hg,he,_⟩ := optimal hb q
  rw [←he]
  refine (lower hb p _ hg).trans ?_
  rw [bill_sum,bill_sum]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ hp hpq _

omit [DecidableEq V] in
theorem cost_nn (hb : Based H W) (hq : 0 ≤ q) : 0 ≤ τ q H := by
  obtain ⟨G,_,he,_⟩ := optimal hb q
  rw [←he,bill_sum]
  exact sum_nonneg fun _ _ => by positivity

theorem rank_inside (hr : ranked H W r) (X : Finset V) :
    ranked (induced H X) X r := by
  intro E he
  obtain ⟨hf,hs⟩ := mem_filter.mp he
  exact ⟨(hr E hf).1,hs,(hr E hf).2.2⟩

theorem inside_inside (H : Graph V) (hy : Y ⊆ X) :
    induced (induced H X) Y = induced H Y := by
  ext E
  simp only [induced,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hy⟩,h.2⟩⟩

theorem by_edits (hr : ranked H W r) (hq : 0 ≤ q) (X : Finset V) :
    τ q (induced H X) ≤ q * edits H X := by
  obtain ⟨I,hi,hc⟩ := clean_exists hr.base X
  let U := {v ∈ X \ I | ∃ E ∈ induced H X, v ∈ E}
  let G : Graph V := U.image fun v => {v}
  have hg : Covers G (induced H X) := by
    constructor
    · intro E he
      obtain ⟨hm,hs⟩ := mem_filter.mp he
      obtain ⟨v,hv,hv'⟩ := not_subset.mp (hi E hm)
      exact ⟨{v},mem_image.mpr ⟨v,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hs hv,hv'⟩,E,he,hv⟩,rfl⟩,singleton_subset_iff.mpr hv⟩
    · intro F hf
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      obtain ⟨E,he,hs⟩ := (mem_filter.mp hv).2
      exact ⟨singleton_nonempty _,E,he,singleton_subset_iff.mpr hs⟩
  refine (lower (rank_inside hr X).base q _ hg).trans ?_
  have hi' : Set.InjOn (fun v : V => ({v} : Finset V)) ↑U :=
    fun _ _ _ _ he => singleton_inj.mp he
  rw [bill_sum,show G = U.image (fun v => {v}) from rfl,sum_image hi']
  simp only [card_singleton,pow_one,sum_const,nsmul_eq_mul,edits,←hc]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hq

end
end Flagship.Containers.Routing.Half

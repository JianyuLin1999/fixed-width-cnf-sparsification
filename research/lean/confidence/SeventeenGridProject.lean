import SeventeenGridOutside

/-!
# The mass seen simultaneously from a row and an outside label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W U X Y : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J Q P A B : Finset I} {i j k : I}

namespace GridPair
variable {β : ℝ}

theorem projects (hu : ∀ R, RowAt f J R → R.card ≤ 6) (hq : RowAt f J Q)
    (he : Q.card = 6) (hk : k ∈ J \ Q)
    {v : V} (hv : v ∈ living W f J) (hk' : v ∉ f k)
    (hi : i ∈ Q) (hi' : v ∉ f i) : v ∈ living W f Q := by
  obtain ⟨hw,hr⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hw,⟨filter_subset _ _,?_⟩,⟨i,mem_omissions.mpr ⟨hi,hi'⟩⟩,v,rfl⟩
  intro hh
  have hx : Q ⊂ omissions f J v := by
    refine ⟨fun x h => mem_omissions.mpr ⟨hq.sub.1 h,(mem_omissions.mp (hh h)).2⟩,?_⟩
    exact fun h => (mem_sdiff.mp hk).2 (h (mem_omissions.mpr ⟨(mem_sdiff.mp hk).1,hk'⟩))
  exact (card_lt_card hx).not_ge ((hu _ hr).trans_eq he.symm)

theorem cover_all (h : Family W w f T) (hu : ∀ R, RowAt f J R → R.card ≤ 6)
    (hq : RowAt f J Q) (he : Q.card = 6) (hk : k ∈ J \ Q)
    (hp : RowAt f J P) (hd : Disjoint P Q) (hn : k ∉ P)
    (hx : extra W w f J P < 2) :
    ∀ i ∈ Q, ∃ v ∈ living W f Q \ f k, v ∉ f i := by
  intro i hi
  have h₁ := h.charge hp (mem_sdiff.mp hk).1 hn
  have h₂ := h.charge hp (hq.sub.1 hi) (fun ht => disjoint_left.mp hd ht hi)
  rw [←pool_charge (mem_sdiff.mp hk).1] at h₁
  rw [←pool_charge (hq.sub.1 hi)] at h₂
  by_contra! hnot
  have hh : Disjoint (pool W f J P \ f k) (pool W f J P \ f i) := by
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
    have ht : v ∈ living W f J :=
      mem_filter.mpr ⟨(mem_core.mp (mem_sdiff.mp hv).1).1,(hp.neighbor hv).1⟩
    have hi' := (mem_sdiff.mp hv').2
    exact hi' (hnot v (mem_sdiff.mpr ⟨projects hu hq he hk ht hk' hi hi',hk'⟩))
  have ha : mass w (pool W f J P \ f k) + mass w (pool W f J P \ f i) ≤
      extra W w f J P := by
    rw [mass,mass,←sum_union hh]
    exact h.mono (union_subset sdiff_subset sdiff_subset)
  linarith only [h₁,h₂,ha,hx]

theorem compare_mass (h : Family W w f T) (hu : ∀ R, RowAt f J R → R.card ≤ 6)
    (ho : ∀ i, Pure H W w T (f i)) (hq : RowAt f J Q)
    (he : Q.card = 6) (hk : k ∈ J \ Q) (hi : i ∈ Q) :
    mass w (living W f Q \ f i) + mass w (bloc W f J Q) ≤
      mass w (pool W f J Q \ f k) + mass w (living W f Q \ f k) := by
  have hl : mass w (living W f Q \ f i) + mass w (bloc W f J Q) ≤
      mass w (living W f J \ f i) := by
    have hd : Disjoint (living W f Q \ f i) (bloc W f J Q) := by
      refine disjoint_left.mpr fun v hv hh => ?_
      obtain ⟨j,hj,hn⟩ := (mem_filter.mp (mem_sdiff.mp hv).1).2.some_out
      have ht : j ∈ omissions f J v := by rwa [(mem_filter.mp hh).2]
      exact hn (mem_omissions.mpr ⟨hj,(mem_omissions.mp ht).2⟩)
    rw [mass,mass,←sum_union hd]
    refine h.mono (union_subset (sdiff_subset_sdiff (living_sub hq.sub.1) Subset.rfl) ?_)
    intro v hv
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hv,by rwa [hh]⟩,
      (mem_omissions.mp (show i ∈ omissions f J v by rwa [hh])).2⟩
  have ht : mass w (living W f J \ f i) = mass w (living W f J \ f k) :=
    add_right_cancel ((joint_omitted ho (hq.sub.1 hi)).trans
      (joint_omitted ho (mem_sdiff.mp hk).1).symm)
  rw [ht] at hl
  refine hl.trans ?_
  have hd : Disjoint (pool W f J Q \ f k) (living W f Q \ f k) := by
    refine disjoint_left.mpr fun _ hv hh =>
      (living_mem (mem_sdiff.mp hh).1).2 (mem_sdiff.mp (mem_sdiff.mp hv).1).1
  unfold mass
  rw [←sum_union hd]
  refine h.mono ?_
  intro v hv
  obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
  by_cases hm : v ∈ core W f Q
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hm,(living_mem hv).2⟩,hk'⟩)
  have hh : ¬∀ j ∈ Q, v ∈ f j := fun e => hm (mem_core.mpr ⟨(living_mem hv).1,e⟩)
  push Not at hh
  obtain ⟨j,hj,hj'⟩ := hh
  exact mem_union_right _ (mem_sdiff.mpr ⟨projects hu hq he hk hv hk' hj hj',hk'⟩)

end GridPair

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

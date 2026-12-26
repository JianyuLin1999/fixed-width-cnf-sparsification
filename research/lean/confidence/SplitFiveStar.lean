import SplitFiveCharge

/-!
# Three pair rows cannot have a common label below cost three

For rows `ij` and `il`, the directed difference from `i` to `k`
contains two disjoint contributions. The row `ij` gives one unit inside
`f j`, and the row `il` gives a shared charge outside `f j`.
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

theorem Family.star_price (h : Family W w f T)
    (hp : RowAt f J {i,j}) (hr : RowAt f J {i,l})
    (hk : k ∈ J) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    3 + extra W w f J {i,k} - extra W w f J {i,l} ≤ left W w f T J := by
  have hi : i ∈ J := hp.sub.1 (by simp)
  have hj : j ∈ J := hp.sub.1 (by simp)
  have hc := h.charge hp hk (by simp [hik.symm,hjk.symm])
  have ha := h.shared_charge hr (by simp : i ∈ ({i,l} : Finset I)) hj hk
    (by simp [hij.symm,hjl]) (by simp [hik.symm,hkl])
  have hd : Disjoint (core W f {i,j} \ f k) ((f i \ f j) \ f k) := by
    apply disjoint_left.mpr
    intro v hv hv'
    exact (mem_sdiff.mp (mem_sdiff.mp hv').1).2
      (core_in (by simp : j ∈ ({i,j} : Finset I)) (mem_sdiff.mp hv).1)
  have he : mass w (core W f {i,j} \ f k) + mass w ((f i \ f j) \ f k) ≤
      mass w (f i \ f k) := by
    unfold mass
    rw [←sum_union hd]
    exact h.mono (union_subset (sdiff_subset_sdiff (core_in (by simp)) Subset.rfl)
      (sdiff_subset_sdiff sdiff_subset Subset.rfl))
  linarith only [hc,ha,he,h.pair_price hi hk]

theorem Family.star_bound (h : Family W w f T)
    (hp : RowAt f J {i,j}) (hq : RowAt f J {i,k}) (hr : RowAt f J {i,l})
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    3 ≤ left W w f T J := by
  have hk : k ∈ J := hq.sub.1 (by simp)
  have hl : l ∈ J := hr.sub.1 (by simp)
  linarith only [h.star_price hp hr hk hij hik hjk hjl hkl,
    h.star_price hp hq hl hij hil hjl hjk hkl.symm]

/-- The two-bit bound holds for arbitrary nonnegative real weights,
including families that have a unit directed difference. -/
theorem Family.four_below_three (h : Family W w f T)
    (hu : left W w f T J < 3) : J.card ≤ 4 := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,hij,hp⟩ := h.some_pair hu (by omega)
  obtain ⟨k,hk,l,hl,hki,hkj,hli,hlj,hkl⟩ := pair_fresh hi hj hij (by omega)
  obtain ⟨o,ho,hoi,hoj,hok,hol⟩ := pair_fifth i j k l hc
  have ha := h.opposite_pair hu hp hij hl ho hol.symm
    (by simp [hli,hlj]) (by simp [hoi,hoj])
  have hb := h.opposite_pair hu hp hij hk ho hok.symm
    (by simp [hki,hkj]) (by simp [hoi,hoj])
  have hq := h.opposite_pair hu ha hol.symm hi hk hki.symm
    (by simp [hli.symm,hoi.symm]) (by simp [hkl,hok.symm])
  have hr := h.opposite_pair hu hb hok.symm hi hl hli.symm
    (by simp [hki.symm,hoi.symm]) (by simp [hkl.symm,hol.symm])
  exact hu.not_ge (h.star_bound hp hq hr hij hki.symm hli.symm hkj.symm hlj.symm hkl)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

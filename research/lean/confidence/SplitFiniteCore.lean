import SplitGridCosts

/-!
# Dropping both cores of complementary rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

/-- Remove *both* common parts from every label, regardless of its side. -/
def residual (W : Finset V) (f : I → Finset V) (J P Q : Finset I) (i : ↥J) :=
  f i.val \ (core W f P ∪ core W f Q)

theorem Family.residual_weight (h : Family W w f T) (p : Match f J P Q)
    (he : P ∪ Q = J) (i : ↥J) :
    mass w (residual W f J P Q i) ≤ left W w f T J - 1 := by
  have aux (R : Finset I) (hr : RowAt f J R) (hi : i.val ∈ R)
      (hu : core W f R ⊆ core W f P ∪ core W f Q) :
      mass w (residual W f J P Q i) ≤ left W w f T J - 1 := by
    have ha : mass w (f i.val \ core W f R) + mass w (core W f R) =
        mass w (f i.val) := sum_sdiff (core_in hi)
    refine (h.mono (sdiff_subset_sdiff (Subset.refl (f i.val)) hu)).trans ?_
    refine le_trans ?_ (h.price_drop hr)
    unfold left
    linarith [h.weight i.val]
  have hi : i.val ∈ P ∪ Q := he.symm ▸ i.property
  exact (mem_union.mp hi).elim (fun hp => aux P p.first hp subset_union_left)
    (fun hq => aux Q p.second hq subset_union_right)

/-- Unit charges imply that every positive point of a side's pool
is omitted by all labels on the other side. -/
theorem Family.pool_skip (h : Family W w f T) (hp : RowAt f J P)
    (hx : extra W w f J P = 1) (hi : i ∈ J) (ho : i ∉ P)
    {v : V} (hv : v ∈ pool W f J P) (hw : 0 < w v) : v ∉ f i := by
  have hs : core W f P \ f i ⊆ pool W f J P :=
    sdiff_subset_sdiff Subset.rfl (core_in hi)
  exact (mem_sdiff.mp (h.forced hs (h.charge hp hi ho) hx.le hv hw)).2

theorem Family.residual_inj (h : Family W w f T) (hs : Separated w f J)
    (he : P ∪ Q = J) (hx : extra W w f J P = 1) (hy : extra W w f J Q = 1) :
    Injective (residual W f J P Q) := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  have hh : f i.val \ f j.val ⊆ (core W f P ∪ core W f Q) \ f j.val := by
    intro v hv
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨?_,hb⟩
    by_contra hu
    have ht : v ∈ residual W f J P Q i := mem_sdiff.mpr ⟨ha,hu⟩
    rw [hij] at ht
    exact hb (mem_sdiff.mp ht).1
  apply (hs i.val i.property j.val j.property hne).not_ge
  refine (h.mono hh).trans ?_
  have hj : j.val ∈ P ∪ Q := he.symm ▸ j.property
  rcases mem_union.mp hj with hp|hq
  · refine le_trans ?_ hy.le
    apply h.mono
    intro v hv
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_left (fun h' => hn (core_in hp h')),
      fun h' => hn (core_in j.property h')⟩
  refine le_trans ?_ hx.le
  apply h.mono
  intro v hv
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_right (fun h' => hn (core_in hq h')),
    fun h' => hn (core_in j.property h')⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split

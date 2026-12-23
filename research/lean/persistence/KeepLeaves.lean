import KeepResidual

/-!
# Every vertex of a minimal repair is blocked after the repair
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

omit [DecidableEq V] in
theorem legal_sub (hy : Legal H Y) (hs : X ⊆ Y) : Legal H X :=
  fun F hf ht => hy F hf (ht.trans hs)

theorem erased (hh : R ∈ repairs H Z) (hv : v ∈ R) :
    ¬Legal H (insert v (Z \ R)) := by
  intro h
  have hs : Z \ R.erase v ⊆ insert v (Z \ R) := by
    intro u hu
    obtain ⟨hu,hx⟩ := mem_sdiff.mp hu
    by_cases h : u = v
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
      ⟨hu,fun hy => hx (mem_erase.mpr ⟨h,hy⟩)⟩))
  have he := (repair_iff.mp hh).2.2 _ (erase_subset v R) (legal_sub h hs)
  exact notMem_erase _ _ (he.symm ▸ hv : v ∈ R.erase v)

theorem make_repair (hr : R ⊆ spare H Z) (hy : Legal H (Z \ R))
    (hh : ∀ v ∈ R, ¬Legal H (insert v (Z \ R))) : R ∈ repairs H Z := by
  refine repair_iff.mpr ⟨hr,hy,fun S hs h => Subset.antisymm hs ?_⟩
  intro v hv
  by_contra hn
  apply hh _ hv
  exact legal_sub h (insert_subset (mem_sdiff.mpr ⟨(mem_sdiff.mp (hr hv)).1,hn⟩)
    (sdiff_subset_sdiff (Subset.refl Z) hs))

theorem at_least_two (hz : ¬Legal H Z) (hh : R ∈ repairs H Z) : 2 ≤ R.card := by
  obtain ⟨hr,hy,_⟩ := repair_iff.mp hh
  have hn : R.Nonempty := by
    by_contra hn
    exact hz (by simpa [not_nonempty_iff_eq_empty.mp hn] using hy)
  obtain ⟨v,hv⟩ := hn
  by_contra! hc
  have he : R = {v} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
    (by simpa using (show R.card ≤ 1 by omega)) |>.symm
  have hs := mem_sdiff.mp (hr hv)
  apply hs.2
  apply (pivotal hs.1 hz).mpr
  apply legal_sub hy
  rw [he]
  exact fun w hw => mem_sdiff.mpr ⟨(mem_erase.mp hw).2,
    fun h => (mem_erase.mp hw).1 (mem_singleton.mp h)⟩

end
end Flagship.Containers.Routing.Persistence

import SpectrumLeaves

/-!
# Every cover of the example costs at least one plus the small weight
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

theorem marker_cost {u : Bool × Fin r → ℝ} (hw : ∀ v, 0 < u v)
    (hb : ∀ j, u (true,j) = 1) (ha : ∀ j, u (false,j) ≤ 1)
    (hl : ∀ j, T ≤ u (false,j) + 1) (ht : T ≤ ∑ i, u (false,i)) :
    Costly (teeth r) u T := by
  intro G hg
  have h (i : Fin r) := hg.1 _ (mem_image_of_mem tooth (mem_univ i))
  choose f hf hs using h
  let c := fun F : Finset (Bool × Fin r) => ∏ v ∈ F, u v
  have hm (A : Graph (Bool × Fin r)) (ha : A ⊆ G) :
      (∑ F ∈ A, c F) ≤ Fragments.price u G :=
    sum_le_sum_of_subset_of_nonneg ha fun _ _ _ =>
      prod_nonneg fun v _ => (hw v).le
  by_cases hh : ∀ i, (false,i) ∈ f i
  · have hi : Injective f := by
      intro i j hij
      have hv := (in_tooth _ _ _).mp (hs j (hij ▸ hh i))
      simpa using hv
    refine le_trans ?_ (hm (univ.image f) (image_subset_iff.mpr fun i _ => hf i))
    rw [sum_image hi.injOn]
    exact ht.trans (sum_le_sum fun i _ => tooth_price (hs i) hb (ha i))
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  obtain ⟨⟨b,j⟩,hj⟩ := hg.2 _ (hf i)
  have hb' : b = true := by
    rcases (in_tooth _ _ _).mp (hs i hj) with ⟨rfl,rfl⟩|h
    · exact (hi hj).elim
    exact h.1
  subst b
  have hij : f j ≠ f i := by
    intro h
    have hx := (in_tooth _ _ _).mp (hs j (h.symm ▸ hj))
    simp at hx
  refine le_trans ?_ (hm {f j,f i} (insert_subset (hf j) (singleton_subset_iff.mpr (hf i))))
  rw [sum_pair hij]
  exact (hl j).trans (add_le_add (tooth_price (hs j) hb (ha j)) (only_back (hs i) hi hb).ge)

theorem teeth_price (hq : 0 < q) (hu : q ≤ 1) (he : (r:ℝ)*q = q+1) :
    Costly (teeth r) (tariff q) (q+1) := by
  exact marker_cost (tariff_pos hq) (fun _ => rfl) (fun _ => hu)
    (fun _ => le_rfl) (by simpa [tariff] using he.ge)

end
end Flagship.Containers.Routing.Precision.Spectrum

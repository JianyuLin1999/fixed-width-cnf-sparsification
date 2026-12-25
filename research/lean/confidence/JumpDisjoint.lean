import JumpCenter

/-!
# Saturation of every intersection at the center
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Onset
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {L R S₀ : Finset I} {i₀ j₀ : I} {u : I → ℝ} {f g : Finset I → ℝ}
variable {C : I → Finset V} {o : I}

theorem no_triple (ho : o ∈ L) (hw : ∀ v, 0 < w v) (hk : L.card = r+1)
    (hc : Costly H w T) (hi : Injective C) (hp : ∀ i ∈ L, Pure H W w T (C i))
    (ht : (r:ℝ)*(T-1) ≤ T) (he : C o ⊆ (L.erase o).biUnion C)
    (h₁ : i₀ ∈ L.erase o) (h₂ : j₀ ∈ L.erase o) (hne : i₀ ≠ j₀) :
    mass w (C i₀ ∩ C j₀ ∩ C o) = 0 := by
  let g (i : I) := C i ∩ C o
  let a (i : I) := if i = i₀ then g i \ C j₀ else g i
  have hsub : C o ⊆ (L.erase o).biUnion a := by
    intro v hv
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp (he hv)
    by_cases hj : v ∈ C j₀
    · exact mem_biUnion.mpr ⟨j₀,h₂,by simpa only [a,if_neg hne.symm] using
        (show v ∈ g j₀ from mem_inter.mpr ⟨hj,hv⟩)⟩
    exact mem_biUnion.mpr ⟨k,hk,by
      have hx : v ∈ g k := mem_inter.mpr ⟨h,hv⟩
      unfold a
      split
      · exact mem_sdiff.mpr ⟨hx,hj⟩
      exact hx⟩
  have hle : T ≤ ∑ i ∈ L.erase o, mass w (a i) := by
    rw [←show mass w (C o) = T from (hp o ho).2.1]
    exact (mass_mono hw hsub).trans (mass_biUnion hw _ _)
  have hup : (∑ i ∈ L.erase o, mass w (g i)) ≤ T :=
    (exhausted ho hw hk hc hi hp he).2.trans ht
  have hlt (i : I) (_ : i ∈ L.erase o) : mass w (a i) ≤ mass w (g i) := by
    unfold a
    split
    · exact mass_mono hw sdiff_subset
    exact le_rfl
  have hh := (sum_eq_sum_iff_of_le hlt).mp (le_antisymm (sum_le_sum hlt) (hup.trans hle)) _ h₁
  rw [show C i₀ ∩ C j₀ ∩ C o = g i₀ ∩ C j₀ from inter_right_comm _ _ _]
  simp only [a,if_pos] at hh
  linarith [mass_split (g i₀) (C j₀) w]

end
end Flagship.Containers.Routing.Precision.Spectrum.Onset
